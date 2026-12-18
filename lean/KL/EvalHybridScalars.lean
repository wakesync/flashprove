-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalHybridScalars.lean: the fixed functions, tables and scan states of int_hybrid. -/
import KL.EvalBits

namespace KL.Eval.Hybrid

/-! **What the fixed functions approximate.** Informally, and with no theorem on it, the following hold for real $y$, where $\sigma(y) = 1 / (1 + \exp(-y))$.

- $\exp^-(y) \approx 2^{22} \exp(-y / 163000)$ for $0 \le y \le 12 \cdot 2^{17}$ (`Hybrid.exp`).
- $\operatorname{sigmoid}(2^{33} y) \approx 2^{30} \sigma(y)$ for $y \ge -12$ (`Hybrid.sigmoid`).
- $\operatorname{logsoftplus}(2^{18} y) \approx 2^{22} \log_2 \ln(1 + \exp y)$ for $-18 \le y \le 128$.
- $\operatorname{silu}_x(2^{30} y) \approx 2^{14} y \sigma(y)$ for $y \le 39$, and $\operatorname{silu}_{BC}(2^{30} y) \approx \operatorname{silu}_z(2^{19} y) \approx 2^{13} y \sigma(y)$ for $y \le 73$ (`Hybrid.siluX`).
- At $2^{22} y$, the decay table has about $2^{26 + y}$ for $-17 \le y < 6$, the weight table $2^{17 + y}$ for $-6 \le y < 18$, and the gain table $2^{12 + y}$ for $0 \le y < 30$ (`Hybrid.exp2Decay`). The extended scan lowers the first two lower ends by $8$.
- $\operatorname{relu2}_{k, n}(2^k y) \approx 2^{n - 1} \max(y, 0)^2$ for $y \le 255$ (`Hybrid.relu2`).
- $\eta_i \approx 2^{22} \log_2(2^{15} / S_i)$ for $i \le 47$ (`Hybrid.downscale`). -/

/-! **Pieces.** Given a list of integers, called starts, the _piece_ of $x \in \mathbb{Z}$ is the index of the last start that is at most $x$, or $0$ if there is none. -/
def pieceOf (starts : List ℤ) (x : ℤ) : ℕ :=
  Nat.findGreatest (fun i => starts.getD i 0 ≤ x) (starts.length - 1)

/-! **Piecewise linear tables.** A _piecewise linear table_ consists of $k, n \in \mathbb{N}$ and lists of integer starts, slopes and constants.
Let the piece of $x \in \mathbb{Z}$ (`Hybrid.pieceOf`) have start $x_0$, slope $a$ and constant $b$. Write $y = x - x_0$ as $2^k u + v$ with $0 \le v < 2^k$. The _value_ at $x$ is
$$a u + b + \lfloor a / 2^n \rfloor \lfloor v / 2^{k - n} \rfloor.$$ -/
structure PiecewiseLinear where
  (k n : ℕ)
  (starts slopes constants : List ℤ)
def PiecewiseLinear.value (C : PiecewiseLinear) (x : ℤ) : ℤ :=
  let i := pieceOf C.starts x
  let y := x - C.starts.getD i 0
  let a := C.slopes.getD i 0
  a * (y / 2 ^ C.k) + C.constants.getD i 0 +
    a / 2 ^ C.n * (y % 2 ^ C.k / 2 ^ (C.k - C.n))

/-! **Tables for the sigmoid linear unit.** A _SiLU piece_, for the sigmoid linear unit (SiLU), consists of $w \in \mathbb{N}$, three integers, the _start_, _slope_ and _zero_, and a list of pairs of integers $(\alpha_i, \zeta_i)$, the _increments_.
A _SiLU table_ consists of $k, n, h \in \mathbb{N}$, a shift in $\mathbb{N}$ and a list of SiLU pieces.
Take a SiLU table and $x \in \mathbb{Z}$. Let $y = x$ if $x \ge 0$, and $y = -1 - x$ otherwise. Take the last piece whose start $u_0$ has $2^k u_0 \le y$, or else the first (`Hybrid.pieceOf`).
Let $q = \lfloor (y - 2^k u_0) / 2^w \rfloor$. With $q_i$ for bit $i$ of $q$ (`onBits`), let
$$a = \text{slope} + \sum_i \alpha_i q_i, \qquad \zeta = \text{zero} + \sum_i \zeta_i q_i.$$
Write $y = 2^k u + r$ with $0 \le r < 2^k$, and let $v = \lceil \lfloor r / 2^{k - n} \rfloor / 2 \rceil$. Let $M$ be $2^h$ plus the start of the last piece.
The _value_ at $x$ is $\operatorname{round}_{\text{shift}}$ (`round`) of
$$\begin{cases} 2^n M + v & \text{if } x \ge 2^k M, \\ a (u - \zeta) + (2^{n - 1} u + v) & \text{if } 0 \le x < 2^k M, \\ a (u - \zeta) - (2^{n - 1} u + v) & \text{otherwise.} \end{cases}$$ -/
structure SiluPiece where
  w : ℕ
  (start slope zero : ℤ)
  increments : List (ℤ × ℤ)
structure Silu where
  (k n h shift : ℕ)
  pieces : List SiluPiece
def Silu.value (C : Silu) (x : ℤ) : ℤ :=
  let y := if x < 0 then -1 - x else x
  let piece (i : ℕ) : SiluPiece := C.pieces.getD i ⟨0, 0, 0, 0, []⟩
  let p := piece (pieceOf (C.pieces.map (2 ^ C.k * ·.start)) y)
  let q := (y - 2 ^ C.k * p.start) / 2 ^ p.w
  let a := p.slope + onBits (p.increments.map fun (αᵢ, _) => αᵢ) q
  let ζ := p.zero + onBits (p.increments.map fun (_, ζᵢ) => ζᵢ) q
  let u := y / 2 ^ C.k
  let v := (y % 2 ^ C.k / 2 ^ (C.k - C.n) + 1) / 2
  let M := (piece (C.pieces.length - 1)).start + 2 ^ C.h
  round (if 2 ^ C.k * M ≤ x then 2 ^ C.n * M + v
    else a * (u - ζ) +
      (if x < 0 then -1 else 1) * (2 ^ (C.n - 1) * u + v)) C.shift

/-! **Power tables.** A _power table_, for powers of two, consists of $k, n \in \mathbb{N}$ and lists of integer _mantissas_ $m_u$, _octaves_ $o_i$ and _means_ $\mu_j$.
For $x \in \mathbb{Z}$, let $i$ be the piece of $\lfloor x / 2^{22} \rfloor$ (`Hybrid.pieceOf`) with the octaves as starts. Of the $22$ bits of $x \bmod 2^{22}$, let the highest $k$ form the number $u$, and the next $n$ the number $v$. The _value_ at $x$ is $\lfloor 2^i / 2 \rfloor (m_u + v)$.
A _scan_ is standard or extended. Let $j = \lfloor x / 2^{22} \rfloor - (o_1 - 8)$. The _value in the standard scan_ is the value. The _value in the extended scan_ is the value plus
$$\begin{cases} \mu_j & \text{if } 0 \le j < 4, \\ 2^{j - 4} \lfloor (m_u + \lfloor 2^n / 2 \rfloor + 8) / 16 \rfloor & \text{if } 4 \le j < 8, \\ 0 & \text{otherwise.} \end{cases}$$ -/
structure Exp2 where
  (k n : ℕ)
  (mantissas octaves means : List ℤ)
def Exp2.value (C : Exp2) (x : ℤ) : ℤ :=
  2 ^ pieceOf C.octaves (x / 2 ^ 22) / 2 *
    (C.mantissas.getD (x / 2 ^ (22 - C.k) % 2 ^ C.k).toNat 0 +
      x % 2 ^ (22 - C.k) / 2 ^ (22 - C.k - C.n))
def Exp2.valueInScan (C : Exp2) (extended : Bool) (x : ℤ) : ℤ :=
  let j := x / 2 ^ 22 - (C.octaves.getD 1 0 - 8)
  let m := C.mantissas.getD (x / 2 ^ (22 - C.k) % 2 ^ C.k).toNat 0
  C.value x + if ¬ extended ∨ j < 0 ∨ 8 ≤ j then 0
    else if j < 4 then C.means.getD j.toNat 0
    else 2 ^ (j - 4).toNat * ((m + 2 ^ C.n / 2 + 8) / 16)

/-! **The exponential of the softmax.** For the starts $0$ and $1 + 2^{17} i$ with $i < 16$, let the piece of $x \in \mathbb{Z}$ (`Hybrid.pieceOf`) have the start $x_0$, the listed factor $a$ and the listed offset $b$. With $u = \lfloor (x - x_0) / 2^{10} \rfloor \bmod 2^7$ and the listed mantissas $m_0, \dots, m_{127}$,
$$\exp^-(x) = a (m_u - b).$$ -/
def exp (x : ℤ) : ℤ :=
  let starts : List ℤ := 0 :: (List.range 16).map (1 + 2 ^ 17 * ·)
  let factors : List ℤ := [32768, 32768, 14665, 6563, 2937, 1315, 589,
    264, 118, 53, 24, 11, 5, 3, 1, 1, 0]
  let offsets : List ℤ :=
    [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 5, 26, 5, 51, 0]
  let mantissas : List ℤ := [
    127, 127, 126, 126, 124, 124, 123, 123, 121, 121, 120, 119, 118, 117,
    117, 116, 115, 115, 114, 114, 112, 112, 111, 111, 109, 109, 108, 108,
    106, 106, 105, 105, 104, 104, 103, 103, 101, 101, 100, 100, 99, 99, 98,
    98, 96, 96, 95, 95, 94, 94, 93, 93, 92, 92, 91, 91, 89, 89, 88, 88, 87,
    87, 86, 86, 85, 85, 84, 84, 83, 83, 82, 82, 81, 81, 80, 80, 79, 79, 78,
    78, 77, 77, 76, 76, 75, 75, 74, 74, 73, 73, 72, 72, 71, 71, 70, 70, 70,
    70, 69, 69, 68, 68, 67, 67, 67, 67, 66, 66, 65, 65, 64, 64, 63, 63, 62,
    62, 61, 61, 60, 60, 60, 60, 59, 59, 58, 58, 57, 57]
  let i := pieceOf starts x
  let u := (x - starts.getD i 0) / 2 ^ 10 % 2 ^ 7
  factors.getD i 0 * (mantissas.getD u.toNat 0 - offsets.getD i 0)

/-! **Sigmoid and logarithm of softplus.** The values (`Hybrid.PiecewiseLinear.value`) of these piecewise linear tables are written $\operatorname{sigmoid}$ and $\operatorname{logsoftplus}$. -/
def sigmoid : PiecewiseLinear where
  k := 21
  n := 8
  starts :=
    [-4501125726208, -103079215104, -94489280512, -85899345920,
    -77309411328, -68719476736, -64424509440, -60129542144,
    -55834574848, -51539607552, -47244640256, -42949672960,
    -40802189312, -38654705664, -36507222016, -34359738368,
    -32212254720, -30064771072, -27917287424, -25769803776,
    -24696061952, -23622320128, -22548578304, -21474836480,
    -20401094656, -19327352832, -18253611008, -17179869184,
    -16106127360, -15032385536, -13958643712, -12884901888,
    -11811160064, -10737418240, -9663676416, -8589934592, -7516192768,
    -6442450944, -5368709120, -4294967296, -3221225472, -2147483648,
    -1073741824, 0, 1073741824, 2147483648, 3221225472, 4294967296,
    5368709120, 6442450944, 7516192768, 8589934592, 9663676416,
    10737418240, 11811160064, 12884901888, 13958643712, 15032385536,
    16106127360, 17179869184, 19327352832, 21474836480, 23622320128,
    25769803776, 27917287424, 30064771072, 32212254720, 34359738368,
    42949672960, 51539607552, 60129542144, 68719476736, 103079215104]
  slopes :=
    [0, 3, 7, 20, 54, 113, 187, 307, 506, 832, 1366, 1973, 2522, 3221,
    4107, 5226, 6633, 8392, 10576, 12532, 14012, 15640, 17426, 19375,
    21492, 23779, 26236, 28855, 31627, 34535, 37556, 40658, 43803,
    46946, 50034, 53007, 55804, 58359, 60609, 62492, 63955, 64956,
    65465, 65465, 64956, 63955, 62492, 60609, 58359, 55804, 53007,
    50034, 46946, 43803, 40658, 37556, 34535, 31627, 28855, 24994,
    20419, 16520, 13260, 10576, 8392, 6633, 5226, 2886, 1077, 398,
    147, 15, 0]
  constants :=
    [6597, 5189, 16471, 42777, 116995, 351413, 578449, 954442,
    1572135, 2589883, 4263855, 7146545, 9159510, 11732726, 15018975,
    19209447, 24542465, 31312668, 39879729, 50863989, 57276161,
    64446034, 72449254, 81366571, 91281686, 102280831, 114450954,
    127879278, 142649112, 158838800, 176517964, 195744686, 216560921,
    238988873, 263027526, 288649073, 315794771, 344374365, 374263721,
    405306513, 437314973, 470073784, 503345696, 536878304, 570410821,
    603682141, 636439651, 668446532, 699487879, 729375623, 757953374,
    785097085, 810716783, 834753939, 857180401, 877995335, 897221239,
    914899812, 931088899, 946177171, 971732275, 992603569, 1009485065,
    1023032312, 1033835780, 1042407193, 1049180974, 1055555823,
    1066984785, 1071247522, 1072822366, 1073533934, 1073735227]
def logSoftplus : PiecewiseLinear where
  k := 6
  n := 0
  starts :=
    [-273154048, -4718592, -2621440, -1572864, -1310720, -1048576,
    -917504, -786432, -655360, -524288, -393216, -327680, -262144,
    -196608, -131072, -65536, 0, 65536, 131072, 196608, 262144,
    327680, 393216, 458752, 524288, 589824, 655360, 786432, 917504,
    1048576, 1179648, 1310720, 1441792, 1572864, 1835008, 2097152,
    2359296, 2621440, 2883584, 3145728, 3670016, 4194304, 4718592,
    5242880, 6291456, 7340032, 8388608, 12582912, 16777216, 25165824,
    33554432]
  slopes :=
    [0, 1477, 1477, 1474, 1469, 1460, 1449, 1432, 1406, 1365, 1323,
    1288, 1247, 1201, 1150, 1095, 1036, 975, 913, 852, 793, 737, 684,
    635, 590, 549, 494, 433, 383, 342, 308, 280, 256, 227, 197, 174,
    156, 141, 128, 114, 99, 87, 78, 67, 57, 49, 37, 26, 19, 13, 0]
  constants :=
    [-108919829, -108913864, -60509428, -36311933, -30272575,
    -24257122, -21265741, -18296455, -15362546, -12481942, -9693152,
    -8338456, -7019216, -5741647, -4511246, -3333454, -2212273,
    -1151517, -153101, 781960, 1654464, 2466291, 3220643, 3920734,
    4570557, 5174162, 5744753, 6754687, 7639620, 8422383, 9121593,
    9751359, 10324055, 10857187, 11785010, 12590154, 13300641,
    13937442, 14514909, 15047910, 15976747, 16784262, 17494855,
    18147035, 19242184, 20175122, 21068775, 23485205, 25230302,
    27679502, 29360128]

/-! **SiLU tables.** The values (`Hybrid.Silu.value`) of these SiLU tables are written $\operatorname{silu}_x$, $\operatorname{silu}_{BC}$ and $\operatorname{silu}_z$. The first and the last have one table for high and one for low precision. -/
def siluX (high_precision : Bool) : Silu :=
  if high_precision then
    { k := 21, n := 7, h := 15, shift := 2, pieces := [
        ⟨25, 0, 1, 3, [(2, 8), (4, 16), (8, 33), (15, 61)]⟩,
        ⟨27, 256, 34, 138, [(7, 31)]⟩, ⟨27, 384, 47, 197, [(5, 24)]⟩,
        ⟨27, 512, 57, 246, [(5, 27)]⟩, ⟨28, 640, 66, 296, []⟩,
        ⟨29, 768, 73, 342, []⟩, ⟨30, 1024, 76, 365, []⟩,
        ⟨29, 1536, 74, 332, []⟩, ⟨29, 1792, 72, 292, []⟩,
        ⟨30, 2048, 69, 214, []⟩, ⟨31, 2560, 66, 109, []⟩,
        ⟨38, 3584, 64, 0, []⟩] }
  else
    { k := 21, n := 7, h := 14, shift := 2, pieces := [
        ⟨25, 0, 1, 2, [(2, 9), (4, 17), (7, 28), (15, 61)]⟩,
        ⟨27, 256, 35, 142, [(6, 28), (12, 56)]⟩, ⟨28, 512, 59, 256, []⟩,
        ⟨29, 640, 69, 314, []⟩, ⟨30, 896, 76, 366, []⟩,
        ⟨30, 1408, 74, 333, [(-4, -90)]⟩, ⟨30, 2432, 67, 147, []⟩,
        ⟨31, 2944, 65, 62, []⟩, ⟨38, 3968, 64, 0, []⟩] }
def siluBC : Silu :=
  { k := 18, n := 7, h := 18, shift := 6, pieces := [
      ⟨25, 0, 1, 20, [(2, 66), (4, 133), (8, 265), (16, 525)]⟩,
      ⟨26, 2048, 33, 1078, [(3, 106), (6, 212)]⟩,
      ⟨26, 3072, 46, 1542, [(2, 77), (5, 192)]⟩,
      ⟨26, 4096, 56, 1933, [(2, 83)]⟩, ⟨25, 4608, 60, 2102, []⟩,
      ⟨26, 4736, 61, 2145, []⟩, ⟨26, 4992, 63, 2235, []⟩,
      ⟨26, 5248, 65, 2327, [(2, 96)]⟩, ⟨26, 5760, 68, 2473, [(1, 51)]⟩,
      ⟨27, 6272, 71, 2630, [(2, 114)]⟩, ⟨26, 7296, 74, 2805, []⟩,
      ⟨27, 7552, 75, 2869, []⟩, ⟨25, 8064, 75, 2868, []⟩,
      ⟨29, 8192, 77, 3015, []⟩, ⟨29, 10240, 76, 2920, [(-2, -259)]⟩,
      ⟨29, 14336, 72, 2336, []⟩, ⟨29, 16384, 70, 1942, [(-2, -482)]⟩,
      ⟨28, 20480, 67, 1177, []⟩, ⟨30, 21504, 66, 862, [(-1, -372)]⟩,
      ⟨29, 29696, 64, 33, [(0, -9), (0, -17)]⟩, ⟨38, 37888, 64, 0, []⟩] }
def siluZ (high_precision : Bool) : Silu :=
  if high_precision then
    { k := 9, n := 7, h := 16, shift := 4, pieces := [
        ⟨16, 0, 4, 25, [(8, 67), (15, 126)]⟩,
        ⟨16, 512, 35, 284, [(6, 56), (12, 111)]⟩, ⟨16, 1024, 57, 493, []⟩,
        ⟨17, 1152, 63, 557, [(6, 73)]⟩, ⟨17, 1664, 73, 685, [(3, 49)]⟩,
        ⟨18, 2176, 77, 754, [(-1, -24)]⟩, ⟨18, 3200, 74, 665, [(-3, -128)]⟩,
        ⟨18, 4224, 69, 428, [(-1, -63)]⟩, ⟨19, 5248, 66, 215, [(-1, -93)]⟩,
        ⟨18, 7296, 65, 125, [(-1, -119)]⟩, ⟨19, 8320, 64, 3, []⟩,
        ⟨29, 9344, 64, 0, []⟩] }
  else
    { k := 10, n := 6, h := 16, shift := 2, pieces := [
        ⟨16, 0, 2, 12, [(4, 34), (8, 67)]⟩,
        ⟨16, 256, 17, 137, [(3, 28), (6, 55)]⟩, ⟨17, 512, 30, 262, []⟩,
        ⟨17, 640, 33, 296, [(3, 39)]⟩, ⟨18, 896, 38, 366, []⟩,
        ⟨19, 1152, 38, 365, [(-2, -73)]⟩, ⟨19, 2176, 34, 183, []⟩,
        ⟨19, 2688, 33, 107, [(-1, -99)]⟩, ⟨29, 3712, 32, 0, []⟩] }

/-! **Decay, weight and gain tables.** These power tables (`Hybrid.Exp2.value`) are the _decay_, _weight_ and _gain table_. -/
def exp2Decay : Exp2 where
  k := 5
  n := 4
  mantissas :=
    [510, 521, 533, 545, 557, 569, 582, 595, 608, 621, 635, 649, 664,
    678, 693, 709, 724, 740, 757, 774, 791, 808, 826, 844, 863, 882,
    901, 921, 942, 963, 984, 1005]
  octaves := -81 :: (List.range 23).map (· - 17)    -- in ℤ
  means := [3, 6, 12, 23]
def exp2Weight : Exp2 where
  k := 6
  n := 5
  mantissas :=
    [2044, 2066, 2089, 2112, 2135, 2158, 2182, 2206, 2230, 2254, 2279,
    2304, 2329, 2355, 2381, 2407, 2433, 2460, 2487, 2514, 2542, 2569,
    2598, 2626, 2655, 2684, 2713, 2743, 2773, 2803, 2834, 2865, 2897,
    2928, 2960, 2993, 3025, 3059, 3092, 3126, 3160, 3195, 3230, 3265,
    3301, 3337, 3373, 3410, 3448, 3485, 3523, 3562, 3601, 3640, 3680,
    3720, 3761, 3802, 3844, 3886, 3928, 3971, 4014, 4058]
  octaves := -70 :: (List.range 24).map (· - 6)    -- in ℤ
  means := [12, 23, 46, 92]
def exp2Gain : Exp2 where
  k := 7
  n := 5
  mantissas :=
    [4092, 4114, 4136, 4159, 4182, 4204, 4227, 4250, 4273, 4297, 4320,
    4344, 4367, 4391, 4415, 4439, 4463, 4488, 4512, 4537, 4561, 4586,
    4611, 4636, 4662, 4687, 4713, 4738, 4764, 4790, 4816, 4842, 4869,
    4895, 4922, 4949, 4976, 5003, 5030, 5057, 5085, 5113, 5140, 5168,
    5197, 5225, 5253, 5282, 5311, 5340, 5369, 5398, 5427, 5457, 5487,
    5517, 5547, 5577, 5607, 5638, 5668, 5699, 5730, 5761, 5793, 5824,
    5856, 5888, 5920, 5952, 5985, 6017, 6050, 6083, 6116, 6149, 6183,
    6216, 6250, 6284, 6319, 6353, 6387, 6422, 6457, 6492, 6528, 6563,
    6599, 6635, 6671, 6707, 6744, 6780, 6817, 6854, 6892, 6929, 6967,
    7005, 7043, 7081, 7120, 7159, 7198, 7237, 7276, 7316, 7356, 7396,
    7436, 7476, 7517, 7558, 7599, 7640, 7682, 7724, 7766, 7808, 7850,
    7893, 7936, 7979, 8023, 8066, 8110, 8154]
  octaves := -64 :: (List.range 30).map (↑)
  means := []

/-! **Requantization.** For $k, b \in \mathbb{N}$ and $x \in \mathbb{Z}$, _requantization_ to $b$ signed bits after a shift by $k$ (`round`, `clampHigh`) is
$$\operatorname{requant}_{k, b}(x) = \operatorname{clamp}_{b - 2,\, 2}(\operatorname{round}_k(x) + 2^{b - 1}) - 2^{b - 1}.$$ -/
def requantize (k b : ℕ) (x : ℤ) : ℤ :=
  clampHigh (round x k + 2 ^ (b - 1)) (b - 2) 2 - 2 ^ (b - 1)

/-! **The squared rectified linear unit.** For $k, n \in \mathbb{N}$ and $x \in \mathbb{Z}$, let $y = x + 2^{k - 1} + 2^{k - n - 1}$ and $p = \max(0, \min(\lfloor y / 2^k \rfloor, 255))$. The _squared rectified linear unit_ is
$$\operatorname{relu2}_{k, n}(x) = p\, \big( 2^{n - 1} (p - 1) + \lfloor (y \bmod 2^k) / 2^{k - n} \rfloor \big).$$ -/
def relu2 (k n : ℕ) (x : ℤ) : ℤ :=
  let y := x + (2 ^ (k - 1) + 2 ^ (k - n - 1))
  let p := max 0 (min (y / 2 ^ k) 255)
  p * (2 ^ (n - 1) * (p - 1) + y % 2 ^ k / 2 ^ (k - n))

/-! **Downscaling.** For $i \in \mathbb{N}$, the _downscaling factor_ is $S_i = a \cdot 2^{11 - \lfloor i / 4 \rfloor}$, where $a = 15, 13, 11, 9$ for $i \bmod 4 = 0, 1, 2, 3$.
Let $\eta_i = b_{i \bmod 4} + 2^{22} \lfloor i / 4 \rfloor$, with the listed $b_0, \dots, b_3$.
The _downscaling index_ of $q \in \mathbb{Z}$ is the greatest $i$ with $1 \le i \le 47$ and $\lfloor (8160 \cdot 2^{15} / S_{i - 1})^2 \rfloor \le q$, or $0$ if there is none. -/
def downscale (i : ℕ) : ℤ :=
  [15, 13, 11, 9].getD (i % 4) 0 * 2 ^ (11 - i / 4)
def downscaleLog (i : ℕ) : ℤ :=
  [390529, 1256447, 2267308, 3481587].getD (i % 4) 0 +
    2 ^ 22 * (i / 4 : ℕ)
def downscaleIndex (q : ℤ) : ℕ :=
  Nat.findGreatest (fun i => (if i = 0 then 0 else
    (8160 * 2 ^ 15) ^ 2 / downscale (i - 1) ^ 2) ≤ q) 47

/-! **Scan states.** A _scan state_ consists of five integers: a _logarithmic decay_ $\lambda$, a _total_ $T$, a number $\rho$ of _rescalings_, and a _near_ and a _far coefficient_.
Take a scan state, a scan (`Hybrid.Exp2.value`) and integers $f$, $w$, $\delta$ and $\ell$. Let $y = \lfloor (\lambda - \delta) / 16 \rfloor$, and let $r$ be the largest of
$$\Big\lfloor \frac{T + 2^{36}}{2^{38}} \Big\rfloor, \quad \Big\lfloor \frac{\lfloor (w - y) / 2^{22} \rfloor - 18}{8} \Big\rfloor + 1, \quad -\Big\lfloor \frac{\lfloor (y + \ell) / 2^{22} \rfloor - f}{8} \Big\rfloor.$$
Let $\lambda' = \lambda - \delta + 2^{29} r$. Let $T_0 = T$ if $r = 0$, and $T_0 = \lfloor T / 256 \rfloor$ for all other $r$. Let $T'$ be $T_0$ plus the value in the scan of the weight table (`Hybrid.exp2Decay`) at $w - \lfloor \lambda' / 16 \rfloor$.
Let $s = 13$ in the extended scan, and $s = 17$ otherwise. The _next state_ has $\lambda'$, $T'$ and $\rho + r$, the near coefficient $\lfloor T' / 2^s \rfloor - \lfloor T_0 / 2^s \rfloor$, and the far coefficient $\lfloor T' / 2^{s + 8} \rfloor - \lfloor T_0 / 2^{s + 8} \rfloor$.
Let scan states $\Sigma$ and $\Sigma'$ have $\rho$ and $\rho'$ rescalings. The _coefficient of_ $\Sigma$ _for_ $\Sigma'$ is the near coefficient of $\Sigma$ if $\rho' = \rho$, its far coefficient if $\rho' = \rho + 1$, and $0$ otherwise. -/
structure ScanState where
  (logDecay total rescalings near far : ℤ)
def ScanState.next (S : ScanState) (extended : Bool) (f w δ ℓ : ℤ) :
    ScanState :=
  let y := (S.logDecay - δ) / 16
  let r := max ((S.total + 2 ^ 36) / 2 ^ 38)
    (max (((w - y) / 2 ^ 22 - 18) / 8 + 1) (-(((y + ℓ) / 2 ^ 22 - f) / 8)))
  let logDecay := S.logDecay - δ + 2 ^ 29 * r
  let T₀ := if r = 0 then S.total else S.total / 256
  let total := T₀ + exp2Weight.valueInScan extended (w - logDecay / 16)
  let s := if extended then 13 else 17
  { logDecay, total, rescalings := S.rescalings + r
    near := total / 2 ^ s - T₀ / 2 ^ s
    far := total / 2 ^ (s + 8) - T₀ / 2 ^ (s + 8) }
def ScanState.coefficient (S S' : ScanState) : ℤ :=
  if S.rescalings = S'.rescalings then S.near
  else if S.rescalings + 1 = S'.rescalings then S.far else 0

end KL.Eval.Hybrid
