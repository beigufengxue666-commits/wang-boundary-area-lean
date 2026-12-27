import Eight.Block

/-! 分式坐标中的非负性。atom 的最后三个参数依次是系数和两个幂次。 -/
noncomputable section
namespace BoundaryArea.Packed
open Form
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace ShortB
open Block Set
def neg : Block 19 18 :=
    (((((((atom 19 18 21168 19 18 + atom 19 18 49392 19 17) + (atom 19 18 77616 19 16 + atom 19 18 105840 19 15)) + ((atom 19 18 134064 19 14 + atom 19 18 162288 19 13) + (atom 19 18 190512 19 12 + atom 19 18 218736 19 11))) +
    (((atom 19 18 204624 19 10 + atom 19 18 176400 19 9) + (atom 19 18 148176 19 8 + atom 19 18 119952 19 7)) + ((atom 19 18 91728 19 6 + atom 19 18 63504 19 5) + (atom 19 18 35280 19 4 + atom 19 18 7056 19 3)))) +
    ((((atom 19 18 3528 17 18 + atom 19 18 11760 15 15) + (atom 19 18 23868 15 14 + atom 19 18 30856 15 13)) + ((atom 19 18 37844 15 12 + atom 19 18 44832 15 11) + (atom 19 18 75340 15 10 + atom 19 18 94088 15 9))) +
    (((atom 19 18 106596 15 8 + atom 19 18 97424 15 7) + (atom 19 18 83716 15 6 + atom 19 18 76728 15 5)) + ((atom 19 18 69740 15 4 + atom 19 18 62752 15 3) + (atom 19 18 37044 15 2 + atom 19 18 24696 15 1))))) +
    (((((atom 19 18 12348 15 0 + atom 19 18 8960 13 13) + (atom 19 18 22352 13 12 + atom 19 18 40288 13 11)) + ((atom 19 18 57552 13 10 + atom 19 18 54992 13 9) + (atom 19 18 41232 13 8 + atom 19 18 33072 13 7))) +
    (((atom 19 18 30432 13 6 + atom 19 18 6112 13 5) + (atom 19 18 34720 12 13 + atom 19 18 2272 11 12)) + ((atom 19 18 6944 10 13 + atom 19 18 98392 10 11) + (atom 19 18 117208 10 10 + atom 19 18 94304 10 9)))) +
    ((((atom 19 18 93352 10 8 + atom 19 18 73808 10 7) + (atom 19 18 54264 10 6 + atom 19 18 34720 10 5)) + ((atom 19 18 15176 10 4 + atom 19 18 480 9 10) + (atom 19 18 2512 9 8 + atom 19 18 4304 9 7))) +
    (((atom 19 18 4064 9 6 + atom 19 18 13264 9 5) + (atom 19 18 19104 9 4 + atom 19 18 23824 9 3)) + ((atom 19 18 21504 9 2 + atom 19 18 15904 9 1) + (atom 19 18 7952 9 0 + atom 19 18 25088 8 10)))))) +
    (((((atom 19 18 1120 7 7 + atom 19 18 4752 7 6) + (atom 19 18 6688 7 5 + atom 19 18 9680 7 4)) + ((atom 19 18 10784 7 3 + atom 19 18 6160 7 2) + (atom 19 18 3360 7 1 + atom 19 18 1680 7 0))) +
    (((atom 19 18 16464 6 8 + atom 19 18 14336 6 6) + (atom 19 18 10192 6 5 + atom 19 18 9072 6 4)) + ((atom 19 18 11760 6 3 + atom 19 18 7840 6 2) + (atom 19 18 3920 6 1 + atom 19 18 32 5 6)))) +
    ((((atom 19 18 1200 5 4 + atom 19 18 18816 4 6) + (atom 19 18 26208 4 4 + atom 19 18 10640 4 3)) + ((atom 19 18 7840 4 2 + atom 19 18 3920 4 1) + (atom 19 18 440 3 4 + atom 19 18 112 3 2))) +
    (((atom 19 18 224 3 1 + atom 19 18 112 3 0) + (atom 19 18 5600 2 4 + atom 19 18 5488 2 2)) + atom 19 18 1540 1 0))))

def pos : Block 19 18 :=
    (((((((atom 19 18 12348 17 17 + atom 19 18 48384 17 16) + (atom 19 18 91140 17 15 + atom 19 18 133896 17 14)) + ((atom 19 18 176652 17 13 + atom 19 18 219408 17 12) + (atom 19 18 262164 17 11 + atom 19 18 291816 17 10))) +
    (((atom 19 18 275940 17 9 + atom 19 18 239904 17 8) + (atom 19 18 197148 17 7 + atom 19 18 154392 17 6)) + ((atom 19 18 111636 17 5 + atom 19 18 68880 17 4) + (atom 19 18 26124 17 3 + atom 19 18 3360 15 16)))) +
    ((((atom 19 18 41664 14 13 + atom 19 18 13888 14 12) + (atom 19 18 2560 13 14 + atom 19 18 10480 13 4)) + ((atom 19 18 28416 13 3 + atom 19 18 35280 13 2) + (atom 19 18 23520 13 1 + atom 19 18 11760 13 0))) +
    (((atom 19 18 93744 12 12 + atom 19 18 147392 12 11) + (atom 19 18 117600 12 10 + atom 19 18 98784 12 9)) + ((atom 19 18 79968 12 8 + atom 19 18 61152 12 7) + (atom 19 18 42336 12 6 + atom 19 18 23520 12 5))))) +
    (((((atom 19 18 4704 12 4 + atom 19 18 7952 11 11) + (atom 19 18 24928 11 10 + atom 19 18 37248 11 9)) + ((atom 19 18 49248 11 8 + atom 19 18 51808 11 7) + (atom 19 18 53808 11 6 + atom 19 18 50208 11 5))) +
    (((atom 19 18 50960 11 4 + atom 19 18 47376 11 3) + (atom 19 18 26880 11 2 + atom 19 18 17920 11 1)) + ((atom 19 18 8960 11 0 + atom 19 18 62496 10 12) + (atom 19 18 1680 9 9 + atom 19 18 3136 8 11)))) +
    ((((atom 19 18 55104 8 9 + atom 19 18 46312 8 8) + (atom 19 18 41272 8 7 + atom 19 18 45472 8 6)) + ((atom 19 18 41160 8 5 + atom 19 18 36848 8 4) + (atom 19 18 24696 8 3 + atom 19 18 16464 8 2))) +
    (((atom 19 18 8232 8 1 + atom 19 18 320 7 8) + (atom 19 18 2352 6 9 + atom 19 18 31948 6 7)) + ((atom 19 18 112 5 5 + atom 19 18 1536 5 3) + (atom 19 18 2240 5 2 + atom 19 18 2240 5 1)))))) +
    ((((atom 19 18 1120 5 0 + atom 19 18 3136 4 7) + (atom 19 18 35952 4 5 + atom 19 18 2420 3 3)) + ((atom 19 18 1120 2 5 + atom 19 18 7896 2 3) + (atom 19 18 784 2 1 + atom 19 18 3920 0 1))) + atom 19 18 1960 0 0))

theorem cert0 : box neg.H pos.H 0 1 2 0 1 1 = true := by decide +kernel
theorem cert10 : box neg.H pos.H 1 2 2 0 1 2 = true := by decide +kernel
theorem cert110 : box neg.H pos.H 2 3 4 1 2 2 = true := by decide +kernel
theorem cert1110 : box neg.H pos.H 3 4 4 2 3 4 = true := by decide +kernel
theorem cert1111 : box neg.H pos.H 3 4 4 3 4 4 = true := by decide +kernel

theorem nonneg {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ poly neg pos x y := by
  apply Block.unit _ _ _ hx hy
  rintro u ⟨hu,hu'⟩ v ⟨hv,hv'⟩
  by_cases h0 : 2*u < 1
  · exact on_box (wt neg pos) cert0 (by norm_num) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  · by_cases h1 : 2*v < 1
    · exact on_box (wt neg pos) cert10 (by norm_num) (by norm_num)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    · by_cases h2 : 4*u < 3
      · exact on_box (wt neg pos) cert110 (by norm_num) (by norm_num)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      · by_cases h3 : 4*v < 3
        · exact on_box (wt neg pos) cert1110 (by norm_num) (by norm_num)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        · exact on_box (wt neg pos) cert1111 (by norm_num) (by norm_num)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)

end ShortB
end BoundaryArea.Packed
end
