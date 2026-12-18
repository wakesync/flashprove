# Functions

A function is a model's arithmetic as tables and constraints, here *rules* (spec/PROTOCOL.md, section 2). Most folders have FUNCTION.md (what it computes and its limits), rules (what is proved), model.py (the same in plain Python) and the GPU pass.

| served as | folders | |
|-|-|-|
| fastest: ten-bit Maverick, up to 8K tokens | ints | small.py plans it |
| the same, 16K to 256K tokens | planes, ints | begin with WHOLE.md in planes |
| hidden: a class of models, up to 8K tokens, and a smaller one up to 128K | menu, with ints and super | one program for all members |
| other specs | one of these | spec/COMPILER.md says which |
| bf16, up to 8K tokens | exact | rules.py plans it |
| hidden-bf16: attention or state space, and three kinds of neurons, up to 8K tokens | hybrid, exact | one program for all members (spec/MIXED.md) |
| bf16, 16K to 128K tokens | far | with the chain of spec/LONG.md |
| all of these | ends, shared | embedding, head, score and safeguard; kernels that several use |
| an extra, without keys or Lean | gained | a further family for classes |

versions.py has the versions of the rules and the score, which programs' first lines name, and the generator's number, which commit keys name. plan/README.md says how to write a function.
