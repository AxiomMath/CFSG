module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspBlockData
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X1PermCheck
public import CFSG.Sporadic.Mathieu.M22

public section

namespace CFSG.QuasithinUnique.Vol2Native.L239

open scoped Pointwise
open CFSG.Blueprint CFSG.Sporadic.Mathieu CFSG.QuasithinUnique.Setup.X1

namespace M22Insp

@[expose] def blk (l : List ℕ) : Finset (Fin 22) :=
  (l.filterMap fun i => if h : i < 22 then some (⟨i, h⟩ : Fin 22) else none).toFinset

@[expose] def tup (c : ℕ) (i : Fin 4) : Fin 22 :=
  ⟨(c / 22 ^ i.val) % 22, Nat.mod_lt _ (by norm_num)⟩

@[expose] def blocks : List (List ℕ) :=
  [[1, 5, 14, 15, 16, 19], [2, 6, 7, 14, 19, 21], [5, 9, 10, 15, 17, 18], [2, 5, 9, 13, 14, 20],
    [2, 8, 13, 17, 18, 21], [3, 6, 7, 10, 15, 16], [8, 10, 14, 15, 20, 21], [0, 5, 7, 10, 19, 20],
    [2, 3, 8, 16, 19, 20], [1, 2, 6, 11, 13, 16], [6, 12, 13, 14, 15, 18], [0, 2, 5, 6, 8, 15],
    [1, 12, 13, 19, 20, 21], [0, 6, 9, 10, 13, 21], [6, 9, 11, 15, 19, 20], [0, 8, 9, 12, 18, 20],
    [4, 14, 17, 18, 19, 20], [0, 2, 10, 14, 16, 18], [2, 9, 12, 15, 16, 21], [0, 1, 2, 9, 17, 19],
    [5, 8, 10, 12, 13, 16], [0, 4, 7, 9, 14, 15], [0, 1, 7, 8, 16, 21], [0, 3, 5, 9, 11, 16],
    [5, 6, 16, 18, 20, 21], [1, 2, 7, 15, 18, 20], [7, 8, 12, 15, 17, 19], [3, 7, 9, 17, 20, 21],
    [1, 6, 8, 10, 18, 19], [1, 2, 4, 8, 12, 14], [5, 7, 11, 13, 15, 21], [1, 5, 6, 7, 9, 12],
    [3, 6, 8, 11, 12, 21], [4, 7, 10, 12, 18, 21], [0, 13, 15, 16, 17, 20], [1, 3, 8, 9, 13, 15],
    [1, 5, 8, 11, 17, 20], [0, 2, 3, 7, 12, 13], [7, 9, 13, 16, 18, 19], [6, 8, 9, 14, 16, 17],
    [1, 2, 3, 5, 10, 21], [2, 4, 10, 13, 15, 19], [1, 7, 10, 13, 14, 17], [0, 1, 4, 5, 13, 18],
    [2, 6, 10, 12, 17, 20], [0, 3, 15, 18, 19, 21], [2, 7, 8, 9, 10, 11], [0, 3, 4, 8, 10, 17],
    [0, 1, 10, 11, 12, 15], [3, 5, 7, 8, 14, 18], [3, 5, 6, 13, 17, 19], [10, 11, 16, 17, 19, 21],
    [0, 1, 3, 6, 14, 20], [2, 5, 11, 12, 18, 19], [4, 6, 7, 8, 13, 20], [4, 9, 11, 12, 13, 17],
    [1, 4, 6, 15, 17, 21], [1, 9, 11, 14, 18, 21], [3, 9, 10, 12, 14, 19], [2, 3, 4, 6, 9, 18],
    [7, 11, 12, 14, 16, 20], [0, 5, 12, 14, 17, 21], [1, 4, 9, 10, 16, 20], [0, 8, 11, 13, 14, 19],
    [1, 3, 4, 7, 11, 19], [2, 4, 5, 7, 16, 17], [2, 3, 11, 14, 15, 17], [4, 8, 11, 15, 16, 18],
    [0, 6, 7, 11, 17, 18], [4, 5, 8, 9, 19, 21], [3, 10, 11, 13, 18, 20], [3, 4, 5, 12, 15, 20],
    [1, 3, 12, 16, 17, 18], [3, 4, 13, 14, 16, 21], [0, 4, 6, 12, 16, 19], [0, 2, 4, 11, 20, 21],
    [4, 5, 6, 10, 11, 14]]

@[expose] def blockParent : List ℕ :=
  [0, 0, 0, 1, 2, 2, 3, 3, 4, 5, 5, 6, 7, 7, 8, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 19,
    20, 21, 21, 22, 23, 23, 25, 26, 27, 27, 28, 28, 30, 30, 31, 33, 34, 34, 35, 36, 37, 39, 42, 43,
    44, 45, 46, 47, 48, 49, 50, 51, 52, 52, 53, 54, 55, 56, 56, 59, 62, 63, 65, 66, 68, 68, 70, 71,
    73]

@[expose] def blockLabel : List ℕ :=
  [0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0,
    0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1,
    1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0]

@[expose] def ksWords : List (List ℤ) :=
  [[-2, -1, -2, -2, -2, -1, -2, -2, 1, 2, 1, 2, 2, 2, 1, 2, 2],
    [-1, -2, -2, -1, -2, -2, -2, -1, -2, -2, -2, -1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 1],
    [-1, -2, -2, -1, -2, -1, 2, 2, 1, 2, 1, 2, 2, 1],
    [-1, -2, -2, -1, -2, -1, -2, -1, -2, 1, 2, 1, 2, 2, 2, 1, 2, 1, 2, 1]]

@[expose] def esWords : List (List ℤ) :=
  [[1, 1, 1, 2, 4, 4, 3, 2], [], [1, 1, 4, 4, 3], [3, 4, 3, 4, 3, 4], [1, 2, 3, 2, 2, 1],
    [3, 4, 3, 1, 4, 1, 1], [1, 1, 3, 4, 3, 1, 4], [3, 1, 3, 1, 3, 1], [4, 4, 3, 1, 1],
    [2, 1, 1, 2, 3, 2], [1, 1, 2, 3, 2, 2], [1, 4, 4, 3, 1], [4, 1, 4, 1, 4, 1], [2, 3, 2, 2, 1, 1],
    [1, 3, 1, 3, 1, 3], [1, 4, 1, 4, 1, 4]]

@[expose] def orb1 : List (List ℕ) :=
  [[2, 6, 7, 14, 19, 21], [6, 8, 9, 14, 16, 17], [1, 2, 4, 8, 12, 14], [5, 7, 11, 13, 15, 21],
    [1, 4, 6, 15, 17, 21], [4, 8, 11, 15, 16, 18], [1, 3, 12, 16, 17, 18], [0, 5, 12, 14, 17, 21],
    [1, 5, 6, 7, 9, 12], [1, 3, 8, 9, 13, 15], [3, 6, 7, 10, 15, 16], [6, 9, 11, 15, 19, 20],
    [2, 3, 8, 16, 19, 20], [4, 5, 8, 9, 19, 21], [2, 4, 5, 7, 16, 17], [1, 9, 11, 14, 18, 21],
    [7, 8, 12, 15, 17, 19], [1, 12, 13, 19, 20, 21], [1, 3, 4, 7, 11, 19], [0, 1, 4, 5, 13, 18],
    [5, 9, 10, 15, 17, 18], [0, 1, 10, 11, 12, 15], [0, 4, 7, 9, 14, 15], [0, 1, 2, 9, 17, 19],
    [0, 3, 15, 18, 19, 21], [5, 8, 10, 12, 13, 16], [0, 2, 5, 6, 8, 15], [2, 5, 11, 12, 18, 19],
    [5, 6, 16, 18, 20, 21], [1, 6, 8, 10, 18, 19], [7, 11, 12, 14, 16, 20], [3, 4, 13, 14, 16, 21],
    [4, 5, 6, 10, 11, 14], [4, 14, 17, 18, 19, 20], [6, 12, 13, 14, 15, 18], [0, 1, 3, 6, 14, 20],
    [2, 9, 12, 15, 16, 21], [3, 5, 7, 8, 14, 18], [7, 9, 13, 16, 18, 19], [2, 5, 9, 13, 14, 20],
    [1, 2, 3, 5, 10, 21], [0, 4, 6, 12, 16, 19], [3, 9, 10, 12, 14, 19], [0, 3, 5, 9, 11, 16],
    [8, 10, 14, 15, 20, 21], [0, 5, 7, 10, 19, 20], [2, 4, 10, 13, 15, 19],
    [10, 11, 16, 17, 19, 21], [0, 1, 7, 8, 16, 21], [0, 2, 10, 14, 16, 18], [0, 8, 11, 13, 14, 19],
    [3, 5, 6, 13, 17, 19], [0, 13, 15, 16, 17, 20], [1, 5, 8, 11, 17, 20], [2, 3, 11, 14, 15, 17],
    [1, 4, 9, 10, 16, 20], [1, 2, 7, 15, 18, 20], [1, 7, 10, 13, 14, 17], [1, 2, 6, 11, 13, 16],
    [3, 4, 5, 12, 15, 20]]

@[expose] def orb1Parent : List ℕ :=
  [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6, 7, 7, 7, 7, 8, 9, 9, 10, 10,
    11, 11, 11, 12, 12, 13, 13, 14, 15, 15, 16, 16, 17, 17, 19, 20, 20, 22, 24, 24, 26, 27, 28, 29,
    30, 31, 33, 38, 42]

@[expose] def orb1Label : List ℕ :=
  [0, 0, 1, 2, 1, 2, 3, 0, 1, 2, 3, 0, 1, 3, 1, 2, 3, 0, 3, 0, 1, 3, 0, 1, 2, 3, 0, 0, 1, 0, 2, 1,
    2, 3, 1, 3, 0, 3, 2, 0, 1, 0, 3, 0, 3, 1, 0, 1, 1, 1, 3, 3, 0, 3, 3, 3, 1, 1, 0, 2]

@[expose] def orb2 : List (List ℕ) :=
  [[2, 8, 13, 17, 18, 21], [4, 9, 11, 12, 13, 17], [2, 6, 10, 12, 17, 20], [3, 6, 8, 11, 12, 21],
    [0, 2, 4, 11, 20, 21], [3, 7, 9, 17, 20, 21], [2, 3, 4, 6, 9, 18], [4, 7, 10, 12, 18, 21],
    [0, 3, 4, 8, 10, 17], [3, 10, 11, 13, 18, 20], [0, 8, 9, 12, 18, 20], [0, 2, 3, 7, 12, 13],
    [0, 6, 9, 10, 13, 21], [4, 6, 7, 8, 13, 20], [0, 6, 7, 11, 17, 18], [2, 7, 8, 9, 10, 11]]

@[expose] def orb2Parent : List ℕ :=
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 4, 4, 4, 6, 7]

@[expose] def orb2Label : List ℕ :=
  [0, 0, 1, 3, 0, 1, 2, 3, 0, 2, 0, 1, 2, 3, 3, 1]

@[expose] def tupleCodes : List ℕ :=
  [166607, 209423, 171275, 156751, 210181, 177577, 149927, 60827, 157239, 13435, 162467, 170981,
    18221, 158625, 18705, 179887, 171201, 156766, 61416, 149685, 17795, 160528, 177752, 18719,
    151530, 13412, 160561, 177664, 169240, 210092, 62802, 149923, 18235, 167593, 171165, 60541,
    62782, 20210, 162181, 209896, 179600, 158603, 205098, 13414, 162572, 18032, 62759, 61025, 17773,
    169273, 156853, 162511, 177171, 54047, 18741, 166534, 173132, 13502, 162506, 18340, 158621,
    18715, 166622, 179873, 160570, 209881, 54048, 151838, 13500, 160627, 60054, 54068, 18265,
    167500, 205041, 172825, 149902, 209925, 20188, 167883, 19970, 60536, 18727, 156443, 19969,
    168954, 173119, 60932, 62789, 20167, 162574, 204769, 173137, 209599, 19968, 167575, 177181,
    20190, 210365, 209441, 170976, 61021, 209419, 205099, 151533, 177669, 62760, 61020, 17759,
    169282, 203142, 178060, 202920, 13391, 169042, 210180, 209115, 62780, 209455, 205056, 60435,
    60347, 209698, 179688, 158295, 205076, 60362, 18516, 17770, 157249, 177567, 158599, 62803,
    60919, 20168, 162559, 209938, 158393, 61403, 17857, 167791, 209126, 60387, 160330, 209696,
    210083, 60450, 54090, 167896, 210093, 177493, 151863, 18034, 209610, 179908, 204768, 17549,
    160333, 204770, 203140, 60871, 54158, 60866, 160636, 209199, 170977, 156370, 210387, 169269,
    60853, 162449, 209608, 179895, 158635, 61293, 156843, 162493, 54051, 60538, 18736, 160575,
    171285, 210167, 166523, 17791, 179877, 20211, 173207, 62745, 162464, 173115, 209885, 202921,
    61315, 205085, 203119, 60934, 62473, 61333, 168943, 177739, 177941, 62767, 151859, 18037, 13417,
    151911, 178047, 179591, 157151, 60369, 158305, 166930, 203153, 156927, 60449, 169040, 209125,
    54157, 18815, 166915, 179689, 166625, 177269, 18331, 13501, 209213, 167491, 60053, 61311,
    166867, 158394, 177757, 62472, 151841, 18342, 156945, 60057, 61328, 203131, 178051, 157235,
    17553, 60383, 13392, 156359, 149891, 54073, 149913, 60809, 158614, 156458, 167588, 167773,
    205078, 160328, 209683, 54070, 54095, 167887, 177475, 62474, 151926, 171196, 61417, 149682,
    205055, 177185, 156857, 177937, 151845, 166853, 203109, 61307, 166919, 158379, 173221, 17550,
    156941, 177479, 203163, 18825, 54091, 18232, 171179, 160531, 17781, 167505, 209434, 210369,
    166849, 209929, 157147, 158306, 157165, 17858, 177273, 203120, 203162, 177255, 149681, 205063,
    149990, 156461, 162176, 149905, 18824, 172824, 169027, 179675, 173111, 60365, 173220, 149979,
    151823, 210400, 209445, 202922, 168952, 173097, 171284, 18517, 156689, 149989, 210391, 160517,
    171187, 179899, 54156, 160638, 13439, 156755, 156373, 18274, 166537, 13434, 169229, 167777,
    179601, 177655, 151529, 156703, 210379, 209214, 20179, 177563, 20201, 172829, 17847, 20157,
    18279, 171175, 151925, 18521, 169225, 162178, 177955, 156685, 13395, 60824]

@[expose] def tupleParent : List ℕ :=
  [0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 8,
    8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 13, 13, 13, 14, 14, 15, 15, 16,
    16, 16, 17, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 20, 21, 21, 21, 21, 22, 22, 22, 23,
    23, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31,
    32, 32, 32, 32, 33, 33, 33, 34, 35, 35, 35, 35, 36, 36, 36, 37, 38, 38, 38, 38, 39, 40, 40, 41,
    41, 42, 42, 43, 43, 43, 44, 44, 45, 45, 46, 46, 46, 47, 47, 47, 48, 48, 48, 49, 49, 49, 50, 51,
    51, 51, 52, 52, 53, 53, 53, 54, 54, 54, 55, 55, 55, 55, 56, 57, 57, 58, 58, 58, 59, 60, 60, 61,
    61, 61, 61, 62, 62, 63, 63, 65, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 71, 72, 72, 72, 73, 74,
    74, 74, 75, 75, 76, 76, 77, 77, 77, 77, 78, 79, 79, 80, 81, 81, 82, 83, 83, 83, 84, 85, 86, 86,
    87, 88, 88, 89, 89, 90, 91, 91, 91, 92, 93, 93, 94, 95, 95, 95, 96, 97, 97, 98, 99, 101, 102,
    102, 103, 104, 105, 106, 106, 107, 107, 107, 108, 108, 109, 113, 114, 115, 115, 115, 117, 118,
    118, 119, 119, 120, 120, 120, 121, 122, 123, 123, 124, 124, 126, 127, 128, 128, 129, 130, 131,
    132, 132, 133, 134, 135, 136, 136, 137, 137, 137, 140, 140, 141, 141, 143, 143, 145, 147, 149,
    150, 151, 152, 153, 154, 156, 157, 157, 158, 160, 160, 161, 162, 163, 165, 166, 167, 167, 169,
    174, 175, 176, 179, 179, 181, 182, 183, 184, 185, 186, 187, 188, 189, 194, 194, 195, 196, 196,
    200, 200, 201, 203, 204, 205, 209, 212, 216, 219, 235, 258, 259, 262, 276, 281]

@[expose] def tupleLabel : List ℕ :=
  [0, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 3, 0,
    1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 3, 0, 1, 2, 3, 0, 2, 3, 0, 2, 1, 2, 0, 1, 3, 0, 1, 2, 3,
    0, 1, 3, 0, 1, 2, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 3, 1, 2, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 3, 0, 1,
    2, 3, 0, 3, 0, 2, 1, 2, 0, 3, 0, 1, 2, 3, 0, 1, 3, 0, 0, 1, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0,
    3, 0, 3, 1, 2, 0, 2, 3, 0, 2, 1, 2, 0, 1, 3, 0, 1, 2, 0, 1, 3, 0, 1, 2, 1, 0, 1, 3, 0, 1, 1, 2,
    3, 0, 1, 3, 0, 1, 2, 3, 1, 0, 3, 0, 1, 2, 1, 0, 2, 0, 1, 2, 3, 1, 3, 1, 3, 0, 1, 3, 1, 3, 1, 3,
    1, 3, 1, 2, 3, 0, 1, 3, 1, 0, 2, 3, 0, 3, 0, 3, 0, 1, 2, 3, 3, 0, 2, 1, 0, 2, 0, 1, 2, 3, 3, 1,
    0, 3, 2, 0, 3, 0, 3, 2, 0, 2, 3, 0, 1, 2, 0, 0, 1, 2, 0, 1, 2, 1, 1, 3, 1, 2, 1, 0, 1, 0, 2, 0,
    1, 3, 1, 3, 1, 1, 2, 0, 2, 3, 2, 0, 3, 0, 3, 0, 1, 3, 0, 3, 2, 3, 0, 3, 1, 2, 1, 2, 3, 1, 1, 0,
    1, 1, 3, 0, 1, 3, 0, 1, 3, 0, 3, 0, 1, 0, 2, 1, 0, 3, 3, 3, 3, 0, 2, 0, 1, 2, 3, 1, 2, 2, 0, 1,
    2, 1, 1, 3, 1, 0, 3, 1, 0, 3, 0, 1, 2, 2, 1, 2, 1, 0, 1, 0, 3, 3, 1, 2, 0, 2, 3, 3, 2, 2, 1, 1,
    2, 2, 3, 0, 1, 0, 3, 1]

@[expose] def delta : Equiv.Perm (Fin 22) :=
  List.formPerm [0, 13] * List.formPerm [1, 4] * List.formPerm [2, 3] * List.formPerm [5, 18] *
    List.formPerm [6, 10] * List.formPerm [7, 12] * List.formPerm [8, 11] * List.formPerm [9, 21] *
    List.formPerm [14, 19] * List.formPerm [15, 20] * List.formPerm [16, 17]

@[expose] def gens : List ↥NativeSporadic.M22 := [m22a, m22b]

@[expose] def ks : List ↥NativeSporadic.M22 :=
  ksWords.map (evalN NativeSporadic.M22 gens)

@[expose] def es : List ↥NativeSporadic.M22 :=
  esWords.map (evalN NativeSporadic.M22 ks)

@[expose] def data : BlockData NativeSporadic.M22 6 4 where
  gens := gens
  B₀ := blk [1, 5, 14, 15, 16, 19]
  H := blocks.map blk
  hp := blockParent
  hl := blockLabel
  ks := ks
  Es := es
  r₁ := blk [2, 6, 7, 14, 19, 21]
  R₁ := orb1.map blk
  p₁ := orb1Parent
  l₁ := orb1Label
  r₂ := blk [2, 8, 13, 17, 18, 21]
  R₂ := orb2.map blk
  p₂ := orb2Parent
  l₂ := orb2Label
  c₁ := 2
  c₂ := 0
  t₀ := tup 166607
  T := tupleCodes.map tup
  tp := tupleParent
  tl := tupleLabel
  e := 7
  u := 3465
  u' := 45

end M22Insp

end CFSG.QuasithinUnique.Vol2Native.L239

end

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp
open scoped Pointwise
open CFSG.Blueprint
set_option maxRecDepth 100000
set_option Elab.async false

public theorem chk_ks_fix :
    ∀ g ∈ data.ks, g • data.B₀ = data.B₀ := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_H_nodup :
    data.H.Nodup := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_Es_nodup :
    data.Es.Nodup := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_num_M :
    data.H.length * (16 * data.T.length) = 2 ^ data.e * data.u := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_harith :
    ∀ k ∈ List.range data.H.length, k ∣ data.H.length →
        k < 1 + data.R₁.length ∧ k < 1 + data.R₂.length := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_Es_comm :
    ∀ e ∈ data.Es, ∀ f ∈ data.Es, e * f = f * e := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_Es_len :
    data.Es.length = 16 := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_B₀_not₂ :
    data.B₀ ∉ data.R₂ := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_R₂_nodup :
    data.R₂.Nodup := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_T_len' :
    data.T.length = 360 := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_t₀_mem :
    ∀ i, data.t₀ i ∈ data.B₀ := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_div₁ :
    ¬ 2 ^ data.e ∣ (2 ^ data.e * data.u') / data.R₁.length := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_Es_fix :
    ∀ e ∈ data.Es, ∀ x ∈ data.B₀, e • x = x := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_T_len :
    data.T.length * 2 = Nat.factorial 6 := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_H_len :
    data.H.length = 77 := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_Es_sq :
    ∀ e ∈ data.Es, e * e = 1 := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_B₀_not₁ :
    data.B₀ ∉ data.R₁ := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_noncentral :
    ∃ k ∈ data.ks, ∃ e ∈ data.Es, k * e ≠ e * k := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_div₂ :
    ¬ 2 ^ data.e ∣ (2 ^ data.e * data.u') / data.R₂.length := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_num_K :
    16 * data.T.length = 2 ^ data.e * data.u' := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_card :
    data.B₀.card = 6 := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_R₁_nodup :
    data.R₁.Nodup := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp
