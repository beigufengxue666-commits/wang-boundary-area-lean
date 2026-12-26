import BoundaryArea.Table

namespace BoundaryArea.Cert
open Set

set_option maxRecDepth 12000
set_option maxHeartbeats 32000000

def polyS1 : Table :=
  [
   [],
   [],
   [],
   [1960, 3920],
   [-1540],
   [0, 784, -5488, 7896, -5600, 1120],
   [-112, -224, -112, 2420, -440],
   [0, -3920, -7840, -10640, -26208, 35952, -18816, 3136],
   [1120, 2240, 2240, 1536, -1200, 112, -32],
   [0, -3920, -7840, -11760, -9072, -10192, -14336, 31948, -16464, 2352],
   [-1680, -3360, -6160, -10784, -9680, -6688, -4752, -1120, 320],
   [0, 8232, 16464, 24696, 36848, 41160, 45472, 41272, 46312, 55104, -25088, 3136],
   [-7952, -15904, -21504, -23824, -19104, -13264, -4064, -4304, -2512, 1680, -480],
   [0, 0, 0, 0, -15176, -34720, -54264, -73808, -93352, -94304, -117208, -98392, 62496, -6944],
   [8960, 17920, 26880, 47376, 50960, 50208, 53808, 51808, 49248, 37248, 24928, 7952, -2272],
   [0, 0, 0, 0, 4704, 23520, 42336, 61152, 79968, 98784, 117600, 147392, 93744, -34720],
   [11760, 23520, 35280, 28416, 10480, -6112, -30432, -33072, -41232, -54992, -57552, -40288, -22352, -8960, 2560],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13888, 41664],
   [-12348, -24696, -37044, -62752, -69740, -76728, -83716, -97424, -106596, -94088, -75340, -44832, -37844, -30856, -23868, -11760, 3360],
   [],
   [0, 0, 0, 26124, 68880, 111636, 154392, 197148, 239904, 275940, 291816, 262164, 219408, 176652, 133896, 91140, 48384, 12348, -3528],
   [],
   [0, 0, 0, -7056, -35280, -63504, -91728, -119952, -148176, -176400, -204624, -218736, -190512, -162288, -134064, -105840, -77616, -49392, -21168]
  ]

theorem testS1_0 : passes ⟨0, 1, 2, 23⟩ ⟨0, 1, 1, 19⟩ polyS1 = true := by
  decide +kernel

theorem testS1_1 : passes ⟨1, 2, 2, 23⟩ ⟨0, 1, 2, 19⟩ polyS1 = true := by
  decide +kernel

theorem testS1_2 : passes ⟨2, 3, 4, 23⟩ ⟨1, 2, 2, 19⟩ polyS1 = true := by
  decide +kernel

theorem testS1_3 : passes ⟨3, 4, 4, 23⟩ ⟨2, 3, 4, 19⟩ polyS1 = true := by
  decide +kernel

theorem testS1_4 : passes ⟨3, 4, 4, 23⟩ ⟨3, 4, 4, 19⟩ polyS1 = true := by
  decide +kernel

theorem positiveS1 {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    0 ≤ val x y polyS1 := by
  obtain ⟨hx₀,hx₁⟩ := hx
  obtain ⟨hy₀,hy₁⟩ := hy
  by_cases h0 : x < 1/2
  · refine sound ⟨0, 1, 2, 23⟩ ⟨0, 1, 1, 19⟩ polyS1 ?_ ?_ testS1_0
    all_goals
      norm_num [Axis.contains]
      constructor <;> linarith
  · by_cases h1 : y < 1/2
    · refine sound ⟨1, 2, 2, 23⟩ ⟨0, 1, 2, 19⟩ polyS1 ?_ ?_ testS1_1
      all_goals
        norm_num [Axis.contains]
        constructor <;> linarith
    · by_cases h2 : x < 3/4
      · refine sound ⟨2, 3, 4, 23⟩ ⟨1, 2, 2, 19⟩ polyS1 ?_ ?_ testS1_2
        all_goals
          norm_num [Axis.contains]
          constructor <;> linarith
      · by_cases h3 : y < 3/4
        · refine sound ⟨3, 4, 4, 23⟩ ⟨2, 3, 4, 19⟩ polyS1 ?_ ?_ testS1_3
          all_goals
            norm_num [Axis.contains]
            constructor <;> linarith
        · refine sound ⟨3, 4, 4, 23⟩ ⟨3, 4, 4, 19⟩ polyS1 ?_ ?_ testS1_4
          all_goals
            norm_num [Axis.contains]
            constructor <;> linarith

end BoundaryArea.Cert
