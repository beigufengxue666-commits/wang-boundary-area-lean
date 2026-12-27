import Eight.Block

/-! 分式坐标中的非负性。atom 的最后三个参数依次是系数和两个幂次。 -/
noncomputable section
namespace BoundaryArea.Packed
open Form
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace ShortA
open Block Set
def neg : Block 19 19 :=
    (((((((atom 19 19 7056 19 19 + atom 19 19 35280 19 18) + (atom 19 19 63504 19 17 + atom 19 19 91728 19 16)) + ((atom 19 19 119952 19 15 + atom 19 19 148176 19 14) + (atom 19 19 176400 19 13 + atom 19 19 204624 19 12))) +
    (((atom 19 19 218736 19 11 + atom 19 19 190512 19 10) + (atom 19 19 162288 19 9 + atom 19 19 134064 19 8)) + ((atom 19 19 105840 19 7 + atom 19 19 77616 19 6) + (atom 19 19 49392 19 5 + atom 19 19 21168 19 4)))) +
    ((((atom 19 19 3528 17 2 + atom 19 19 12348 15 18) + (atom 19 19 24696 15 17 + atom 19 19 37044 15 16)) + ((atom 19 19 62752 15 15 + atom 19 19 69740 15 14) + (atom 19 19 76728 15 13 + atom 19 19 83716 15 12))) +
    (((atom 19 19 97424 15 11 + atom 19 19 106596 15 10) + (atom 19 19 94088 15 9 + atom 19 19 75340 15 8)) + ((atom 19 19 44832 15 7 + atom 19 19 37844 15 6) + (atom 19 19 30856 15 5 + atom 19 19 23868 15 4))))) +
    (((((atom 19 19 11760 15 3 + atom 19 19 6112 13 11) + (atom 19 19 30432 13 10 + atom 19 19 33072 13 9)) + ((atom 19 19 41232 13 8 + atom 19 19 54992 13 7) + (atom 19 19 57552 13 6 + atom 19 19 40288 13 5))) +
    (((atom 19 19 22352 13 4 + atom 19 19 8960 13 3) + (atom 19 19 34720 12 2 + atom 19 19 2272 11 2)) + ((atom 19 19 15176 10 9 + atom 19 19 34720 10 8) + (atom 19 19 54264 10 7 + atom 19 19 73808 10 6)))) +
    ((((atom 19 19 93352 10 5 + atom 19 19 94304 10 4) + (atom 19 19 117208 10 3 + atom 19 19 98392 10 2)) + ((atom 19 19 6944 10 0 + atom 19 19 7952 9 12) + (atom 19 19 15904 9 11 + atom 19 19 21504 9 10))) +
    (((atom 19 19 23824 9 9 + atom 19 19 19104 9 8) + (atom 19 19 13264 9 7 + atom 19 19 4064 9 6)) + ((atom 19 19 4304 9 5 + atom 19 19 2512 9 4) + (atom 19 19 480 9 2 + atom 19 19 25088 8 1)))))) +
    (((((atom 19 19 1680 7 10 + atom 19 19 3360 7 9) + (atom 19 19 6160 7 8 + atom 19 19 10784 7 7)) + ((atom 19 19 9680 7 6 + atom 19 19 6688 7 5) + (atom 19 19 4752 7 4 + atom 19 19 1120 7 3))) +
    (((atom 19 19 3920 6 8 + atom 19 19 7840 6 7) + (atom 19 19 11760 6 6 + atom 19 19 9072 6 5)) + ((atom 19 19 10192 6 4 + atom 19 19 14336 6 3) + (atom 19 19 16464 6 1 + atom 19 19 1200 5 4)))) +
    ((((atom 19 19 32 5 2 + atom 19 19 3920 4 6) + (atom 19 19 7840 4 5 + atom 19 19 10640 4 4)) + ((atom 19 19 26208 4 3 + atom 19 19 18816 4 1) + (atom 19 19 112 3 6 + atom 19 19 224 3 5))) +
    (((atom 19 19 112 3 4 + atom 19 19 440 3 2) + (atom 19 19 5488 2 3 + atom 19 19 5600 2 1)) + atom 19 19 1540 1 4))))

def pos : Block 19 19 :=
    (((((((atom 19 19 26124 17 17 + atom 19 19 68880 17 16) + (atom 19 19 111636 17 15 + atom 19 19 154392 17 14)) + ((atom 19 19 197148 17 13 + atom 19 19 239904 17 12) + (atom 19 19 275940 17 11 + atom 19 19 291816 17 10))) +
    (((atom 19 19 262164 17 9 + atom 19 19 219408 17 8) + (atom 19 19 176652 17 7 + atom 19 19 133896 17 6)) + ((atom 19 19 91140 17 5 + atom 19 19 48384 17 4) + (atom 19 19 12348 17 3 + atom 19 19 3360 15 2)))) +
    ((((atom 19 19 13888 14 5 + atom 19 19 41664 14 4) + (atom 19 19 11760 13 16 + atom 19 19 23520 13 15)) + ((atom 19 19 35280 13 14 + atom 19 19 28416 13 13) + (atom 19 19 10480 13 12 + atom 19 19 2560 13 2))) +
    (((atom 19 19 4704 12 11 + atom 19 19 23520 12 10) + (atom 19 19 42336 12 9 + atom 19 19 61152 12 8)) + ((atom 19 19 79968 12 7 + atom 19 19 98784 12 6) + (atom 19 19 117600 12 5 + atom 19 19 147392 12 4))))) +
    (((((atom 19 19 93744 12 3 + atom 19 19 8960 11 14) + (atom 19 19 17920 11 13 + atom 19 19 26880 11 12)) + ((atom 19 19 47376 11 11 + atom 19 19 50960 11 10) + (atom 19 19 50208 11 9 + atom 19 19 53808 11 8))) +
    (((atom 19 19 51808 11 7 + atom 19 19 49248 11 6) + (atom 19 19 37248 11 5 + atom 19 19 24928 11 4)) + ((atom 19 19 7952 11 3 + atom 19 19 62496 10 1) + (atom 19 19 1680 9 3 + atom 19 19 8232 8 10)))) +
    ((((atom 19 19 16464 8 9 + atom 19 19 24696 8 8) + (atom 19 19 36848 8 7 + atom 19 19 41160 8 6)) + ((atom 19 19 45472 8 5 + atom 19 19 41272 8 4) + (atom 19 19 46312 8 3 + atom 19 19 55104 8 2))) +
    (((atom 19 19 3136 8 0 + atom 19 19 320 7 2) + (atom 19 19 31948 6 2 + atom 19 19 2352 6 0)) + ((atom 19 19 1120 5 8 + atom 19 19 2240 5 7) + (atom 19 19 2240 5 6 + atom 19 19 1536 5 5)))))) +
    ((((atom 19 19 112 5 3 + atom 19 19 35952 4 2) + (atom 19 19 3136 4 0 + atom 19 19 2420 3 3)) + ((atom 19 19 784 2 4 + atom 19 19 7896 2 2) + (atom 19 19 1120 2 0 + atom 19 19 1960 0 3))) + atom 19 19 3920 0 2))

theorem cert0 : box neg.H pos.H 0 1 2 0 1 1 = true := by decide +kernel
theorem cert1 : box neg.H pos.H 1 2 2 0 1 1 = true := by decide +kernel

theorem nonneg {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ poly neg pos x y := by
  apply Block.unit _ _ _ hx hy
  rintro u ⟨hu,hu'⟩ v ⟨hv,hv'⟩
  by_cases h0 : 2*u < 1
  · exact on_box (wt neg pos) cert0 (by norm_num) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  · exact on_box (wt neg pos) cert1 (by norm_num) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)

end ShortA
end BoundaryArea.Packed
end
