#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Deterministic offline unit tests for scripts/audit_fp2_models.py."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts import audit_fp2_models as audit


class TestAuditFP2Models(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        ref = subprocess.run(["git", "rev-parse", "--verify", "--quiet", audit.ARCHIVE],
                             cwd=ROOT, capture_output=True)
        if ref.returncode == 1:
            raise unittest.SkipTest(f"Required Git ref absent: {audit.ARCHIVE}")
        ref.check_returncode()
        cls.report = audit.run_audit()
        cls.by_id = {m["id"]: m for m in cls.report["models"]}

    def test_deterministic_digest(self) -> None:
        second = audit.run_audit()
        self.assertEqual(self.report["audit_digest_sha256"], second["audit_digest_sha256"])
        self.assertEqual(
            audit.render_markdown_summary(self.report).split("### Host observations")[0],
            audit.render_markdown_summary(second).split("### Host observations")[0],
        )

    def test_archive_projection_and_drift(self) -> None:
        catalog = {m["id"]: m["config"] for m in audit.build_model_catalog()}
        for name, wrapped, text in (
            ("deepseek", "deepseek_v41_flash_wrapped", "deepseek_v41_flash_text_bf16"),
            ("glm", "glm_53_flash_wrapped", "glm_53_flash_text_bf16"),
            ("qwen4", "qwen4_35b_a3b_wrapped", "qwen4_35b_a3b_text"),
            ("qwen38", None, "qwen38_27b_text"),
        ):
            path, digest = audit.PINS[name]
            raw = subprocess.check_output(["git", "show", f"{audit.ARCHIVE}:{path}"], cwd=ROOT)
            self.assertEqual(audit.hashlib.sha256(raw).hexdigest(), digest)
            config = json.loads(raw)
            if wrapped:
                self.assertEqual(catalog[wrapped], config)
            self.assertEqual(catalog[text], config["text_config"])
            config["text_config"]["hidden_size"] += 1
            with patch.object(subprocess, "check_output", return_value=json.dumps(config).encode()):
                with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                    audit.archived_config(name)

    def test_stale_markdown(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            doc = Path(tmp) / "audit.md"
            doc.write_text(audit.render_markdown_summary(self.report).replace("PASS_PRE_HOLLOW", "PASS"))
            self.assertEqual(audit.main(["--check-md", str(doc)]), 1)

    def test_host_independence(self) -> None:
        with patch.object(audit.start, "lacks", return_value="missing"), patch.object(
            audit.menu_look, "check_kind", side_effect=ModuleNotFoundError(name="torch")
        ):
            missing = audit.run_audit()
        catalog = audit.build_model_catalog()
        refused = subprocess.CompletedProcess([], 1, "", "REFUSED: test")
        with patch.object(audit, "build_model_catalog", return_value=catalog), patch.object(
            audit.start, "lacks", return_value=None
        ), patch.object(subprocess, "run", return_value=refused), patch.object(audit.menu_look, "check_kind"):
            present = audit.run_audit()
        for report, status in [(missing, "SKIPPED_MISSING_HOST_DEPS"), (present, "REFUSED")]:
            self.assertEqual(report["audit_digest_sha256"], self.report["audit_digest_sha256"])
            for m in report["models"]:
                self.assertEqual(m["checker_results"]["start_py_member"]["status"], status)
            self.assertIn(status, audit.render_markdown_summary(report))

    def test_probe_errors(self) -> None:
        with patch.object(audit.start, "lacks", return_value=None), patch.object(subprocess, "run") as run:
            for code, line in [(1, "Traceback"), (2, "FAILED"), (3, "MISSING")]:
                run.return_value = subprocess.CompletedProcess([], code, "", line)
                self.assertEqual(audit.probe_start_py_member(ROOT)["status"], "ERROR")
            run.side_effect = OSError()
            self.assertEqual(audit.probe_start_py_member(ROOT)["status"], "ERROR")

    def test_derived_limits(self) -> None:
        for mid in ("qwen4_35b_a3b_text", "deepseek_v41_flash_text_bf16"):
            fields = {x["field"] for x in self.by_id[mid]["gap_analysis"]["limit_violations"]}
            self.assertNotIn("rms_norm_eps", fields)
            if mid.startswith("qwen"):
                self.assertNotIn("head_dim", fields)

    def test_spec_engine_positive_controls_pass(self) -> None:
        controls = self.report["spec_engine_controls"]
        self.assertGreaterEqual(len(controls), 4)
        for name, res in controls.items():
            self.assertEqual(res["status"], "PASS", f"control failed: {name} -> {res}")

    def test_positive_control_llama4_maverick_toy(self) -> None:
        m = self.by_id["control_llama4_maverick_toy"]
        cr = m["checker_results"]
        self.assertEqual(cr["known_words_of"]["status"], "PASS")
        self.assertTrue(cr["known_static_schema"]["in_known_TYPES"])
        self.assertEqual(cr["menu_released"]["hidden"]["family"], "ints")
        self.assertEqual(cr["check_kind"]["hybrid"]["status"], "PASS")
        self.assertEqual(cr["statement_source"]["status"], "PASS")
        self.assertEqual(cr["statement_fits"]["hidden"]["status"], "FITS")
        self.assertEqual(cr["statement_fits"]["hidden"]["matched_family"], "LlamaLike")
        self.assertEqual(cr["statement_fits"]["hidden-bf16"]["status"], "FITS")
        self.assertEqual(cr["statement_fits"]["hidden-bf16"]["matched_family"], "Hidden")
        self.assertEqual(m["gap_analysis"]["limit_violations"], [])
        self.assertEqual(m["gap_analysis"]["operator_gaps"], [])

    def test_positive_control_nemotron_super_toy(self) -> None:
        m = self.by_id["control_nemotron_super_toy"]
        cr = m["checker_results"]
        self.assertEqual(cr["known_words_of"]["status"], "PASS")
        self.assertEqual(cr["menu_released"]["hidden"]["family"], "super")
        self.assertEqual(cr["check_kind"]["hybrid"]["status"], "PASS")
        self.assertEqual(cr["statement_source"]["status"], "PASS")
        self.assertEqual(cr["statement_fits"]["hidden"]["status"], "FITS")
        self.assertEqual(cr["statement_fits"]["hidden"]["matched_family"], "NemotronLike")
        self.assertEqual(cr["statement_fits"]["hidden-bf16"]["status"], "FITS")
        self.assertEqual(cr["statement_fits"]["hidden-bf16"]["matched_family"], "Hidden")
        self.assertEqual(m["gap_analysis"]["limit_violations"], [])
        self.assertEqual(m["gap_analysis"]["operator_gaps"], [])

    def test_reduced_toys_fit_general_wide_family(self) -> None:
        for mid in (
            "control_mixtral_toy",
            "deepseek_reduced_toy",
            "glm_reduced_toy",
            "qwen4_reduced_toy",
        ):
            m = self.by_id[mid]
            cr = m["checker_results"]
            self.assertEqual(cr["known_words_of"]["status"], "PASS", mid)
            self.assertEqual(cr["menu_released"]["hidden"]["family"], "wide", mid)
            self.assertEqual(cr["statement_source"]["status"], "PASS", mid)
            self.assertEqual(cr["statement_fits"]["hidden"]["status"], "FITS", mid)
            self.assertEqual(cr["statement_fits"]["hidden"]["matched_family"], "General", mid)

    def test_wrapped_target_models_refused_by_known_words_of(self) -> None:
        for mid, expected_wrapper in (
            ("deepseek_v41_flash_wrapped", "deepseek_v41"),
            ("glm_53_flash_wrapped", "glm5_next"),
            ("qwen4_35b_a3b_wrapped", "qwen4_moe"),
        ):
            m = self.by_id[mid]
            wo = m["checker_results"]["known_words_of"]
            self.assertEqual(wo["status"], "REFUSED", mid)
            self.assertIn("only gemma4, llama4, mistral3 are read", wo["reason"])
            self.assertIn(expected_wrapper, wo["reason"])
            self.assertEqual(m["checker_results"]["statement_source"]["status"], "REFUSED", mid)
            self.assertTrue(m["needs_hf_config_check"], f"expected NEEDS_HF_CONFIG_CHECK for {mid}")

    def test_quantized_targets_flag_quantization_config(self) -> None:
        for mid in ("deepseek_v41_flash_wrapped", "glm_53_flash_wrapped"):
            only_v = self.by_id[mid]["checker_results"]["known_static_schema"]["only_violations"]
            self.assertTrue(
                any(v.startswith("quantization_config") for v in only_v),
                f"{mid} missing quantization_config violation: {only_v}",
            )

    def test_depth_refusals_directly_from_menu_look(self) -> None:
        for mid, expected_layers in (("deepseek_v3_baseline", "61"), ("qwen38_27b_text", "64")):
            mr = self.by_id[mid]["checker_results"]["menu_released"]["hidden"]
            self.assertEqual(mr["status"], "REFUSED", mid)
            self.assertIn(f"needs {expected_layers} layers", mr["reason"])

    def test_target_operator_gaps_captured(self) -> None:
        ds_ops = set(self.by_id["deepseek_v41_flash_text_bf16"]["gap_analysis"]["operator_gaps"])
        self.assertIn("shared_expert_with_multi_topk(top_k=6,gated_silu)", ds_ops)
        self.assertIn("attention:mla_low_rank_qkv_o", ds_ops)
        self.assertIn("router_scoring:sqrtsoftplus", ds_ops)
        self.assertIn("residual:multi_stream_hc(streams=4)", ds_ops)
        self.assertIn("lexical_memory:engram_ngram_lookup", ds_ops)

        glm_ops = set(self.by_id["glm_53_flash_text_bf16"]["gap_analysis"]["operator_gaps"])
        self.assertIn("shared_expert_with_multi_topk(top_k=8,gated_silu)", glm_ops)
        self.assertIn("attention:mla_low_rank_qkv_o", glm_ops)
        self.assertIn("recurrence:kda_channel_decay_linear_attention", glm_ops)
        self.assertIn("residual:multi_stream_hc(streams=4)", glm_ops)

        qwen_ops = set(self.by_id["qwen4_35b_a3b_text"]["gap_analysis"]["operator_gaps"])
        self.assertIn("shared_expert_with_multi_topk(top_k=8,gated_silu)", qwen_ops)
        self.assertIn("attention:output_gate(sigmoid)", qwen_ops)
        self.assertIn("recurrence:gated_deltanet_linear_attention", qwen_ops)
        self.assertIn("residual:multi_stream_hc(streams=4)", qwen_ops)
        self.assertIn("lexical_memory:ple_ngram_lookup", qwen_ops)

    def test_cli_json_and_doc_sync(self) -> None:
        doc_path = ROOT / "docs/FP2_MODEL_EXTENSION_AUDIT.md"
        proc_check = subprocess.run(
            [sys.executable, str(ROOT / "scripts/audit_fp2_models.py"), "--check-md", str(doc_path)],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc_check.returncode, 0, proc_check.stdout + proc_check.stderr)

        proc_json = subprocess.run(
            [sys.executable, str(ROOT / "scripts/audit_fp2_models.py"), "--json"],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc_json.returncode, 0, proc_json.stderr)
        parsed = json.loads(proc_json.stdout)
        self.assertEqual(parsed["audit_digest_sha256"], self.report["audit_digest_sha256"])

    def test_hygiene_no_em_dash_or_personal_paths(self) -> None:
        files = [
            ROOT / "scripts/audit_fp2_models.py",
            ROOT / "tests/test_audit_fp2_models.py",
            ROOT / "docs/FP2_MODEL_EXTENSION_AUDIT.md",
        ]
        forbidden_home = "/" + "home/"
        for path in files:
            text = path.read_text()
            self.assertNotIn("\u2014", text, f"em-dash found in {path.name}")
            self.assertNotIn("/" + "Users/", text)
            self.assertNotIn(forbidden_home, text, f"personal path found in {path.name}")


if __name__ == "__main__":
    unittest.main()
