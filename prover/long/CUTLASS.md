# Uses of NVIDIA's libraries for long requests
This adds to [../CUTLASS.md](../CUTLASS.md), whose first sentences hold here too.

| file | what is ours beyond tile sizes |
|---|---|
| functions/planes/project.cu, cross.cu | As the files of functions/ints that they follow. cross.cu's epilogue writes to other cards. |
| functions/planes/whole.cu | As functions/ints/attend.cu. A launch lists the tiles of some bands of queries with some bands of keys, and the epilogue of P v adds to sums of 128 bits in memory. |
| functions/menu/far.cu | As functions/ints/attend.cu and planes/whole.cu, for a slot's own chunk and for pieces of earlier ones. |
| functions/menu/far_super.cu | The same for the family super, after functions/super/attend.cu, with the tile of P v from planes/whole.cu on signed bytes. |
| functions/menu/far_project.cu | As functions/ints/project.cu: the product of linear.cuh, for slots that hold chunks. |
| prover/inner.cu | The depth's second mode also serves rows that lie in pieces of 128. |

The files of this folder have plain kernels only. So has functions/menu/turn.cu, which writes to other cards, and gather.cu copies between cards by the runtime's calls. Neither they nor functions/planes and menu have inline PTX of their own.

**Origins.** functions/planes/common.cuh was mostly cut from functions/ints/common.cuh, and passes.cpp from the prover's other files. whole.cu's scores, weights, tables and P v were cut from functions/ints/attend.cu, and its joining of segments is like the usual online or split softmax (CREDITS.md). project.cu keeps unused steps (mean keys, short vectors, split scores); CREDITS.md names SageAttention as close work. In functions/menu far.cu was cut from ints/attend.cu and whole.cu (over two fifths of its lines are the latter's), far_super.cu from super/attend.cu and whole.cu, and far_project.cu from ints/project.cu. far.cu and far_project.cu keep unused arms for the family wide, which have never run. deal.h, gather.cu and turn.cu are new text, after published ideas (CREDITS.md). We know of no third party's code in packed.cu and needs.cpp.
