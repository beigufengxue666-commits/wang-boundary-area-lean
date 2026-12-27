import Eight.Block

/-! 分式坐标中的非负性。atom 的最后三个参数依次是系数和两个幂次。 -/
noncomputable section
namespace BoundaryArea.Packed
open Form
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace LongB
open Block Set
def neg : Block 25 15 :=
    (((((((atom 25 15 8232 25 15 + atom 25 15 539392 23 15) + (atom 25 15 1481760 23 14 + atom 25 15 864360 23 13)) + ((atom 25 15 4704 23 12 + atom 25 15 3894520 21 15) + (atom 25 15 26577600 21 14 + atom 25 15 56636160 21 13))) +
    (((atom 25 15 45298456 21 12 + atom 25 15 11984616 21 11) + (atom 25 15 310464 21 10 + atom 25 15 6674024 19 15)) + ((atom 25 15 90269760 19 14 + atom 25 15 408924600 19 13) + (atom 25 15 808719800 19 12 + atom 25 15 751338000 19 11)))) +
    ((((atom 25 15 321725712 19 10 + atom 25 15 55430760 19 9) + (atom 25 15 2328480 19 8 + atom 25 15 3000984 17 15)) + ((atom 25 15 79788576 17 14 + atom 25 15 700772520 17 13) + (atom 25 15 2741394336 17 12 + atom 25 15 5365824296 17 11))) +
    (((atom 25 15 5521657680 17 10 + atom 25 15 3009893040 17 9) + (atom 25 15 837726120 17 8 + atom 25 15 106062264 17 7)) + ((atom 25 15 4346496 17 6 + atom 25 15 290696 15 15) + (atom 25 15 17404800 15 14 + atom 25 15 315126672 15 13))))) +
    (((((atom 25 15 2419956376 15 12 + atom 25 15 9139194472 15 11) + (atom 25 15 18400460672 15 10 + atom 25 15 20653793160 15 9)) + ((atom 25 15 13160485800 15 8 + atom 25 15 4710204576 15 7) + (atom 25 15 897654912 15 6 + atom 25 15 79672824 15 5))) +
    (((atom 25 15 2328480 15 4 + atom 25 15 2968 13 15) + (atom 25 15 645120 13 14 + atom 25 15 30569112 13 13)) + ((atom 25 15 527540784 13 12 + atom 25 15 4091577832 13 11) + (atom 25 15 16059062576 13 10 + atom 25 15 34374374760 13 9)))) +
    ((((atom 25 15 42062797920 13 8 + atom 25 15 30138527496 13 7) + (atom 25 15 12622345120 13 6 + atom 25 15 2981378400 13 5)) + ((atom 25 15 364833000 13 4 + atom 25 15 19527480 13 3) + (atom 25 15 310464 13 2 + atom 25 15 316176 11 13))) +
    (((atom 25 15 19625288 11 12 + atom 25 15 396062312 11 11) + (atom 25 15 3471430920 11 10 + atom 25 15 15128202272 11 9)) + ((atom 25 15 35663702376 11 8 + atom 25 15 48013700856 11 7) + (atom 25 15 37980041792 11 6 + atom 25 15 17667632136 11 5)))))) +
    ((((((atom 25 15 4682315400 11 4 + atom 25 15 657632080 11 3) + (atom 25 15 42900816 11 2 + atom 25 15 1012536 11 1)) + ((atom 25 15 4704 11 0 + atom 25 15 4130504 9 11) + (atom 25 15 128812776 9 10 + atom 25 15 1441575528 9 9))) +
    (((atom 25 15 7533685784 9 8 + atom 25 15 20429986040 9 7) + (atom 25 15 30775906448 9 6 + atom 25 15 26679497208 9 5)) + ((atom 25 15 13298940000 9 4 + atom 25 15 3679641560 9 3) + (atom 25 15 521547600 9 2 + atom 25 15 32429040 9 1)))) +
    ((((atom 25 15 619864 9 0 + atom 25 15 13264944 7 9) + (atom 25 15 248478160 7 8 + atom 25 15 1871656528 7 7)) + ((atom 25 15 6301684200 7 6 + atom 25 15 10845145952 7 5) + (atom 25 15 10268672024 7 4 + atom 25 15 5315760248 7 3))) +
    (((atom 25 15 1426336960 7 2 + atom 25 15 176032696 7 1) + (atom 25 15 7365400 7 0 + atom 25 15 193802560 5 6)) + ((atom 25 15 1021218808 5 5 + atom 25 15 2036209352 5 4) + (atom 25 15 2062059416 5 3 + atom 25 15 1059297744 5 2))))) +
    ((((atom 25 15 248411192 5 1 + atom 25 15 19833312 5 0) + (atom 25 15 24276 4 6 + atom 25 15 9646672 3 5)) + ((atom 25 15 97894632 3 4 + atom 25 15 215455056 3 3) + (atom 25 15 192980912 3 2 + atom 25 15 87309216 3 1))) +
    (((atom 25 15 14925624 3 0 + atom 25 15 7896448 1 3) + (atom 25 15 16889000 1 2 + atom 25 15 507784 1 1)) + (atom 25 15 2557312 1 0 + atom 25 15 872872 0 1)))))

def pos : Block 25 15 :=
    (((((((atom 25 15 98784 24 15 + atom 25 15 123480 24 14) + (atom 25 15 1771840 22 15 + atom 25 15 8090880 22 14)) + ((atom 25 15 10372320 22 13 + atom 25 15 3806712 22 12) + (atom 25 15 56448 22 11 + atom 25 15 6017984 20 15))) +
    (((atom 25 15 58417800 20 14 + atom 25 15 186043200 20 13) + (atom 25 15 246601768 20 12 + atom 25 15 139230336 20 11)) + ((atom 25 15 28911960 20 10 + atom 25 15 1034880 20 9) + (atom 25 15 5319216 18 15 + atom 25 15 100110360 18 14)))) +
    ((((atom 25 15 631888320 18 13 + atom 25 15 1775591888 18 12) + (atom 25 15 2452013760 18 11 + atom 25 15 1707766368 18 10)) + ((atom 25 15 581109760 18 9 + atom 25 15 85571640 18 8) + (atom 25 15 3725568 18 7 + atom 25 15 1160096 16 15))) +
    (((atom 25 15 45016440 16 14 + atom 25 15 558522384 16 13) + (atom 25 15 3038118328 16 12 + atom 25 15 8263677376 16 11)) + ((atom 25 15 12006464008 16 10 + atom 25 15 9593584000 16 9) + (atom 25 15 4207258440 16 8 + atom 25 15 970133472 16 7))))) +
    (((((atom 25 15 104225352 16 6 + atom 25 15 3725568 16 5) + (atom 25 15 42896 14 15 + atom 25 15 4363800 14 14)) + ((atom 25 15 121856448 14 13 + atom 25 15 1364689288 14 12) + (atom 25 15 7266685456 14 11 + atom 25 15 20267893976 14 10))) +
    (((atom 25 15 31409005760 14 9 + atom 25 15 27954825360 14 8) + (atom 25 15 14417726400 14 7 + atom 25 15 4216791040 14 6)) + ((atom 25 15 653460192 14 5 + atom 25 15 46163880 14 4) + (atom 25 15 1034880 14 3 + atom 25 15 44856 12 14)))) +
    ((((atom 25 15 4526928 12 13 + atom 25 15 132355896 12 12) + (atom 25 15 1579691808 12 11 + atom 25 15 9014592248 12 10)) + ((atom 25 15 27083876912 12 9 + atom 25 15 45622826040 12 8) + (atom 25 15 44763968832 12 7 + atom 25 15 25937719192 12 6))) +
    (((atom 25 15 8740818240 12 5 + atom 25 15 1625499960 12 4) + (atom 25 15 150270400 12 3 + atom 25 15 5676552 12 2)) + ((atom 25 15 56448 12 1 + atom 25 15 1375864 10 12) + (atom 25 15 58756848 10 11 + atom 25 15 868764496 10 10)))))) +
    ((((((atom 25 15 5799194336 10 9 + atom 25 15 19782088964 10 8) + (atom 25 15 37157992256 10 7 + atom 25 15 40230776936 10 6)) + ((atom 25 15 25508104512 10 5 + atom 25 15 9328480560 10 4) + (atom 25 15 1868417600 10 3 + atom 25 15 185397408 10 2))) +
    (((atom 25 15 7565376 10 1 + atom 25 15 83496 10 0) + (atom 25 15 9067744 8 10 + atom 25 15 208728816 8 9)) + ((atom 25 15 1846951768 8 8 + atom 25 15 7727559240 8 7) + (atom 25 15 16746439080 8 6 + atom 25 15 20162027072 8 5)))) +
    ((((atom 25 15 13748769288 8 4 + atom 25 15 5192073088 8 3) + (atom 25 15 1018510808 8 2 + atom 25 15 90639360 8 1)) + ((atom 25 15 2644824 8 0 + atom 25 15 9682428 6 8) + (atom 25 15 228616248 6 7 + atom 25 15 1539854204 6 6))) +
    (((atom 25 15 4061421176 6 5 + atom 25 15 5459760144 6 4) + (atom 25 15 3926799888 6 3 + atom 25 15 1449748648 6 2)) + ((atom 25 15 245338880 6 1 + atom 25 15 14260848 6 0) + (atom 25 15 415744 5 7 + atom 25 15 154635240 4 5))))) +
    ((((atom 25 15 531184628 4 4 + atom 25 15 768601112 4 3) + (atom 25 15 542330328 4 2 + atom 25 15 180088560 4 1)) + ((atom 25 15 20141704 4 0 + atom 25 15 11478348 2 4) + (atom 25 15 50449624 2 3 + atom 25 15 55264924 2 2))) + ((atom 25 15 22843256 2 1 + atom 25 15 7783540 2 0) + (atom 25 15 3557260 0 2 + atom 25 15 394604 0 0)))))

theorem cert00 : box neg.H pos.H 0 1 2 0 1 2 = true := by decide +kernel
theorem cert01 : box neg.H pos.H 0 1 2 1 2 2 = true := by decide +kernel
theorem cert100 : box neg.H pos.H 2 3 4 0 1 2 = true := by decide +kernel
theorem cert1010 : box neg.H pos.H 3 4 4 0 1 4 = true := by decide +kernel
theorem cert1011 : box neg.H pos.H 3 4 4 1 2 4 = true := by decide +kernel
theorem cert11 : box neg.H pos.H 1 2 2 1 2 2 = true := by decide +kernel

theorem nonneg {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ poly neg pos x y := by
  apply Block.unit _ _ _ hx hy
  rintro u ⟨hu,hu'⟩ v ⟨hv,hv'⟩
  by_cases h0 : 2*u < 1
  · by_cases h1 : 2*v < 1
    · exact on_box (wt neg pos) cert00 (by norm_num) (by norm_num)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    · exact on_box (wt neg pos) cert01 (by norm_num) (by norm_num)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  · by_cases h1 : 2*v < 1
    · by_cases h2 : 4*u < 3
      · exact on_box (wt neg pos) cert100 (by norm_num) (by norm_num)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      · by_cases h3 : 4*v < 1
        · exact on_box (wt neg pos) cert1010 (by norm_num) (by norm_num)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        · exact on_box (wt neg pos) cert1011 (by norm_num) (by norm_num)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    · exact on_box (wt neg pos) cert11 (by norm_num) (by norm_num)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)

end LongB
end BoundaryArea.Packed
end
