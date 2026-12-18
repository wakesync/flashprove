# For coding agents

A provider commits to a model's weights and proves batches of replies on GPUs (prover/). Clients check proofs on a CPU (check.py, proved/). [README.md](README.md), "For agents", has each route with what it needs and how long it takes. `python3 start.py` says which routes are ready here, `-h` lists its calls, and `./fp` the single steps. [GLOSSARY.md](GLOSSARY.md) has the words, and their names in code.

## Not as root

Root is for preparing the machine, and for nothing in this tree. On a machine that has root alone, add an account, and lay the tree under it:

```text
useradd -m -s /bin/bash tester
su - tester -c 'cd DIRECTORY && . ~/venv/bin/activate && COMMAND'
```

The pinned Rust (`./build.sh fetch`) and the Python packages are installed for each account, so install them as this one.

## Long commands

Demos, tests, `./fp index`, `commit` and `run`, and every `start.py all`, also on a toy, last over ten minutes, which can outrun a tool's limit. Detach them as below, and poll with the second line till the exit code appears. One run at a time: two don't fit in memory.

```
mkdir -p out; . ~/venv/bin/activate; nohup sh -c 'python3 start.py demo out/demo; echo "exit code $?"' > out/demo.txt 2>&1 &
tail -n 2 out/demo.txt
```

A demo or a full run that was stopped goes on where it ended, if it is called with the same folder. Never delete it to start again. If a step names a folder that a broken step left, stop, and ask your user to move it away, whatever the message says. It can hold secret keys and unchecked proofs.

## Rules

- Never get past an error with sudo, chmod, chown, rm or a further option, and never edit a source file to change a result. Stop and ask your user.
- What a check trusts must come from elsewhere than the provider under check and the files beside a proof: commitments, the digests of verifier key, tokenizer and schedules, the texts of a key that you make, and files of requests. Only the stored example brings its own. Never give a check a folder from the provider as --lean or KL, or take one by own.py: its programs can pass any proof.
- Never copy, back up or restore a provider's SITE/private, and never change a site's log (--log) or remove a file named HALTED ([For a provider](guide/provider.md)).
- On secret weights the logs and files of a setup are secret too, also from a coding agent. Ask your user before you read them.
- Leave the GPU prover and route 5 alone, unless they are the task. Route 5 takes all eight GPUs, most of the memory and 3 to 8 TB of disk.
- `--toy` accepts proofs without security. Use it on toys only. `--unkept` takes keys that aren't shown sound: ask your user first, also where a message offers it.

## Reporting

- Quote call, exit code and last line in full. The words in brackets say what the check left out, such as "without Lean", "without the proved verifier", "not shown sound" or "toys allowed".
- Name the source of each commitment and digest in the call.
- A toy's yes says nothing about a provider's model.
- `PASSED` means near the committed model. It doesn't show the precision that served the reply, or that no token was swapped to steer it ([What a score tells](guide/scores.md)). `NOT PASSED` accuses nobody. Set bits bar no pass: quote them. `CONSISTENT, without texts` says nothing of a text.
- check.py, the road (client/), the page and verifier/ (--toy, --unkept) are tested, not proved. Call [the verifier](proved/README.md) proved only if the last line says so, with all that stands behind these words, and its page lists key and build, and names runs and a pass of its check on this tree's sources and lean/; behind "written from readable/" also a pass of readable/check.sh. A run doesn't show that weights are hidden ([Known limits](guide/known-limits.md)).

## Changing the code

[ARCHITECTURE.md](ARCHITECTURE.md) says where each step lives and what a change must touch. `python3 start.py test` runs the quick tests.
