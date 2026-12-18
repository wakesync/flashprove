# The model

No weight, tokenizer, template or configuration file of any model is in this repository. Fetch them from their makers, under their licences.

## Where the files are

| Model | Hugging Face repository | Revision |
|---|---|---|
| Llama 4 Maverick (Meta), bf16 | [meta-llama/Llama-4-Maverick-17B-128E-Instruct](https://huggingface.co/meta-llama/Llama-4-Maverick-17B-128E-Instruct) | dff10dcbf5f6c311daf14b037cb3dc51ed94c832 |
| Nemotron 3 Super (NVIDIA), bf16 | [nvidia/NVIDIA-Nemotron-3-Super-120B-A12B-BF16](https://huggingface.co/nvidia/NVIDIA-Nemotron-3-Super-120B-A12B-BF16) | 2dc98e2afe4face0e4ce40972a915c45368bd34a |

Meta grants access on request. With an account that has accepted the licence, Hugging Face's tool fetches a folder (748 GiB for Maverick):

```text
hf download REPOSITORY --revision REVISION --local-dir CHECKPOINT
```

CHECKPOINT needs the safetensors files, config.json, tokenizer.json and the chat template. Only the text model is used.

## How the commitment is made

```text
python3 run/lean.py build
python3 start.py build client verifier gpu
python3 run/kit.py plan PK --spec hidden
python3 run/setup.py CHECKPOINT PK SITE --mark DIR
```

Without the first line the keys are outside the theorems, and setup wants `--unkept`. `./fp index` and `./fp commit` do the last two lines from spec and parameters. setup.py converts the weights, commits to them under fresh PRF keys, makes the commit proofs, and prints the four trusted digests. It also fetches vLLM by uv, and wants about 2,200 GiB for Maverick. DIR lies on another disk, and the service takes the same one ([For a provider](provider.md)). `--spec bf16` goes the same way, and only reorders heads (5 GB). Fastest converts first, since its public numbers follow from the weights ([run/README.md](../run/README.md), "Specs").

Two setups of the same files give different commitments, so nobody can make a provider's again from the public files. A voucher must have seen it made, or be shown weights and PRF key and make it again, for which there is no tool here, and must hold all files of the checkpoint to the maker's ([Known limits](known-limits.md), 6).

Public weights need no hiding. With `--published` setup.py commits under a PRF key that all know, so the same converted files and prover key give the same model commitment on any machine. [client/kits.txt](../client/kits.txt) lists such commitments, and a client's check names them. The commit proof and links then show the weights and the model's kind. The safeguard, copies and batches keep secret PRF keys for the clients' texts, but no theorem has this case. These calls are meant to make a listed one again, and setup.py says whether it is listed. In V fastest's came again twice or more, once by one call from the released weights (82 minutes), and bf16's once; the others weren't tried. Under this tree's keys fastest's came again once, on a handed plan and converted files. Of V's three listed roots (the new ones have each met a root's and a twin's proof, two of them by hand) one has met a twin's proof, to a site's own commitment (by the runs that we found). On the files that clients take no theorem ties a site to a published root. The second call needs the first, or --lean, since keys without Lean's programs give another commitment.

```text
python3 run/lean.py build
python3 start.py all CHECKPOINT FOLDER --spec fastest --published
```

run/convert.py ends with one sum for its files, and says whether they are those that it lists. Both models gave the listed files. That needs H100s of 80 GB and the packages of requirements.txt (torch 2.9.1 for CUDA 12.8), and was shown on AMD hosts only. Other cards, libraries or hosts may give other files. Maverick takes about 20 GPU minutes and 35 GiB of memory.

A client can check both digests without the weights:

```text
python3 run/kit.py make PK HOME/public VK
python3 run/ask.py HOME --remake CHECKPOINT
```

The first makes the verifier key from a prover key of the client's own ([For a client](client.md)). The second compares the tokenizer's with the maker's small files, which must come from the maker, with none added. In all models but Llama 4 it names two tokens that changed numbers, and passes even if the weights' rows didn't follow, so ask the voucher ([Known limits](known-limits.md), 7).

## Linked commitments

- **Fresh copies.** A copy of the weights serves as many proofs as the parameters name, tries included, which no verifier counts: 16,000, in hidden, hidden-bf16 and bf16-alone 17,000 (under `--linked` 10,300 in bf16 and 7,900 in hidden-bf16). The service then makes another, and a *link* ties it to the same commitment. A site ends after about 41 such changes, or another share.
- **Further keys or safeguards** take a site of their own. With `run/setup.py --beside SITE --safeguards DIR` the weights keep their commitment, and so does an equal safeguard under the same constraints. Unless both sites are linked, setup refuses a commit program under another label. No theorem has a key of your own beside the listed files on one commitment. Such sites share the first tables' PRF keys, earlier sites must stay, neither may be published, five stand together under the usual shares and 16 under smaller ones (--share, fixed at setup), and hiding and completeness hold in part at best, behind `run/lean.py beside`. With `--same-copy` the new site also takes the present copy and counts in its share; hiding is then claimed for neither site. The provider picks among the keys that a client takes.
- **Fresh commitments,** an option in all specs. With `--linked` clients take a *root*, a further commitment to the weights, and a *twin* shows that the site's rows equal it. A later linked site commits anew under fresh PRF keys and keeps the root, by the same shares. Clients pin the root alone, whose label names no form, settings or version; on the files that they take, commitments to weights that come with the proofs are covered for each set and safeguard named ahead. The error about doubles, and hiding holds in part, or is argued ([claims](what-is-proved.md#by-spec)). All listed sets have linked keys too, of which 16 are claimed for their twins (12 of 22 had no batch behind links; lean/RUNS.md).
- **Not linked:** the specs, which are separate conversions; a class's weights under another class; bf16 and bf16-alone (below) ([spec/LIMITS.md](../spec/LIMITS.md), "Commitments, safeguards and links"; [what has run](../run/README.md#what-has-run)).

## What is proved is a function of these weights

| Spec | Function | What is public | Where it departs from the released model |
|---|---|---|---|
| fastest | [ints](../functions/ints/FUNCTION.md), recipe "ten" | the shape, and numbers fitted to the weights, in a file | weights and activations are rounded; curves such as exp are approximated in pieces; some values are clamped; faint attention keys are dropped |
| hidden | [menu](../functions/menu/FUNCTION.md), with ints in the recipe "twelve" and [super](../functions/super/FUNCTION.md) | a *class*: kinds of layers, their formats, largest sizes and budgets | the same, finer on Maverick |
| bf16 | [exact](../functions/exact/FUNCTION.md) | one bounded shape, with Llama 4's order of layers and position tables | sums are exact, and it rounds less often than a GPU; ties go up; exp and SiLU are close approximations |
| hidden-bf16 | [hybrid](../functions/hybrid/FUNCTION.md) | kinds of layers, bounds at the two models' sizes, one base of angles, Mamba's sizes | as bf16; squared neurons have a floor and a clamp, the scan's step is clamped, and keys drop after 16 to 24 octaves of decay |

Fastest proves its function up to 256K tokens, and bf16 and hidden-bf16 up to 8K. Hidden reaches 8K by a second class, about 3% coarser on Maverick at 1K, and three times as far off on one set of Python, and 128K by a third, for Llama 4's and Nemotron's kinds, of which only these two models were tried. Past 8K bf16 has another function, a variant of the same text on the same commitment, and nothing relates their replies, so a test of one says nothing of the other. See [Known limits](known-limits.md#long-requests).

[spec/WEIGHTS.md](../spec/WEIGHTS.md) has the converted files' form. No proof checks a converter, and the commit proof shows format and ranges, not that the weights are any good. [Performance](performance.md) has the accuracy.

## Other models

- **hidden** takes the models of its class, and other specs in integers take keys of their own: [Your own model](your-model.md).
- **bf16** takes models of Llama 4's type that fit its text, of which only Maverick was tried. The spec bf16-alone (`--alone`, which start.py all takes by itself for other models), on a commitment of its own and listed up to 8K in whole slots, hides which layers turn, and also takes dense models of the types llama, mistral and phi3 with SiLU, heads of up to 128, no biases and sizes that fit its public bounds. Its listed keys fit only RoPE base 500,000, unscaled, and heads of 128. Others need keys of their own (./fp index), which show their base or leave the tables private (longrope only so). Setup refuses a model whose attention changes within the greatest length, as by a window or a shorter context. It has proved no trained model but Maverick.
- **hidden-bf16** takes Maverick and Nemotron on a commitment of its own. It keeps the bf16 weights, but moves powers of two between gains and scales and rounds the rates of decay, and a model can miss by its values. It is built to hide which one answers; blind tests from 1K to 8K (earlier keys; under these, at 8K, a small one didn't tell them apart) didn't tell the two apart, and two leans by model, at 4K and 8K, didn't repeat on 720 fresh batches a model, nor did a scorer's at 8K (AUC 0.55, there 0.51), which a close variant showed once (0.57, then 0.51 by the same providers); a small lean the other way (pooled with hidden's), one batch of 2,880 past a bar of the earlier tests (equal by PRF key), a bit that read low at 8K (p = 0.014 over five sets, one-sided, after the look; mostly from one) and a forerunner's failed bar are unexplained ([Known limits](known-limits.md), 9).
- Unlisted keys get a verdict only from clients who make and keep them, and Lean keeps few shapes ([Known limits](known-limits.md), 2 and 4). Under others a commitment may not fix the layout.
- The rule on [scores](scores.md) was set on Maverick, and can be too kind or too harsh on others. Its bars go by the model's text, so other weights under a listed text get them unmarked. Other texts, as fastest's with numbers fitted to other weights, have bars up to 1,024 tokens alone, marked as unread; past that only exact replies pass.
- `./fp fits MEMBER CLASS` says whether a model's [text](../spec/MODELS.md), not its weights, fits a class. It takes a source or a member's spec, which is as secret as the weights. Texts name no type of checkpoint, so ask `start.py member` whether a converter takes it. It doesn't know [the GPU prover's limits](../spec/TAKEN.md).
