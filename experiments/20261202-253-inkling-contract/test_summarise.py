"""Exercise the registration gate without writing in the checkout or running any fixture."""
import hashlib
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from summarise import EXPECTED, HERE, read, summarise


class Registration(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.directory = Path(tmp.name)
        for name in EXPECTED:
            shutil.copyfile(HERE / 'runs' / name, self.directory / name)

    def verdict(self):
        return summarise(self.directory)['registered_verdict']

    def test_committed_five_pass(self):
        self.assertEqual(self.verdict(), 'PASS')

    def test_missing_run(self):
        (self.directory / EXPECTED[-1]).unlink()
        self.assertEqual(self.verdict(), 'FAIL')

    def test_variant_one_with_passing_comparisons(self):
        path = self.directory / EXPECTED[0]
        record = read(path)
        record['variant'] = 1
        path.write_text(json.dumps(record))
        result = summarise(self.directory)
        self.assertEqual(result['per_run'][path.name]['comparison_verdict'], 'PASS')
        self.assertEqual(result['registered_verdict'], 'FAIL')

    def test_wrong_pin_even_if_all_five_agree(self):
        for path in self.directory.iterdir():
            record = read(path)
            record['fixtures']['F0']['pinned_file_sha256']['stock']['config.json'] = 'f' * 64
            payload = {k: record[k] for k in ('fixtures', 'controls')}
            record['fixtures_sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True).encode()).hexdigest()
            path.write_text(json.dumps(record))
        result = summarise(self.directory)
        self.assertTrue(result['deterministic'])
        self.assertEqual(result['registered_verdict'], 'FAIL')

    def test_wrong_contract(self):
        path = self.directory / EXPECTED[1]
        record = read(path)
        record['contract'] += '-other'
        path.write_text(json.dumps(record))
        self.assertEqual(self.verdict(), 'FAIL')

    def test_digest_must_describe_payload(self):
        path = self.directory / EXPECTED[1]
        record = read(path)
        record['fixtures']['F6']['lo_id'] += 1
        path.write_text(json.dumps(record))
        self.assertEqual(self.verdict(), 'FAIL')


if __name__ == '__main__':
    unittest.main()
