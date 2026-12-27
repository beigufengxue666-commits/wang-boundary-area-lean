import BoundaryArea.Cert

/-! # 二元区间证书。先处理第二个变量，转置系数后处理第一个变量。 -/
namespace BoundaryArea.Cert

abbrev Table := List Poly

noncomputable def val (x y : ℝ) : Table → ℝ
  | [] => 0
  | p::ps => ev y p + x * val x y ps

def put : Poly → Table → Table
  | [], ps => ps.map (0 :: ·)
  | p, [] => p.map (fun i => [i])
  | a::p, q::qs => (a::q)::put p qs

def flip : Table → Table
  | [] => []
  | p::ps => put p (flip ps)

theorem val_put (x y : ℝ) (p : Poly) (ps : Table) :
    val x y (put p ps) = ev x p + y * val x y ps := by
  induction p generalizing ps with
  | nil =>
    induction ps with
    | nil => simp [val, put, ev]
    | cons q qs ih =>
      simp only [put, List.map_cons, val, ev, Int.cast_zero] at ih ⊢
      rw [ih]
      ring
  | cons a p ih =>
    cases ps with
    | nil =>
      specialize ih []
      rw [show put p [] = p.map (fun i => [i]) by cases p <;> rfl] at ih
      simp only [put, List.map_cons, val, ev] at ih ⊢
      rw [ih]
      ring
    | cons q qs =>
      simp only [put, val, ev, ih]
      ring

theorem val_flip (x y : ℝ) (ps : Table) : val y x (flip ps) = val x y ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [flip, val_put, ih, val]

structure Axis where
  a : ℤ
  b : ℤ
  d : ℤ
  n : ℕ

def Axis.contains (s : Axis) (x : ℝ) :=
  0 < s.d ∧ (s.a : ℝ) ≤ s.d*x ∧ (s.d : ℝ)*x < s.b

def fits (s : Axis) (ps : Table) := ps.all (fun p => decide (p.length ≤ s.n))
def rows (s : Axis) (ps : Table) := ps.map (change s.a s.b s.d s.n)

theorem rows_nonneg (s : Axis) {y : ℝ} (hy : s.contains y) (ps : Table)
    (hs : fits s ps = true) (x : ℝ) (h : ∀ v : ℝ, 0 ≤ v → 0 ≤ val x v (rows s ps)) :
    0 ≤ val x y ps := by
  obtain ⟨v, hv, hd, he⟩ := param hy.1 hy.2.1 hy.2.2
  have hh : ∀ t : Table, fits s t = true →
      val x v (rows s t) = (s.d+s.d*v)^s.n * val x y t := by
    intro t
    induction t with
    | nil => simp [val,rows]
    | cons p ps ih =>
      intro hf
      have hh : p.length ≤ s.n ∧ fits s ps = true := by
        simpa only [fits,List.all_cons, Bool.and_eq_true, decide_eq_true_eq] using hf
      change val x v (change s.a s.b s.d s.n p :: rows s ps) = _
      rw [val, val, ev_change _ _ _ _ _ _ _ hh.1 he, ih hh.2]
      ring
  exact nonneg_of_mul_nonneg_right ((hh ps hs) ▸ h v hv) (pow_pos hd _)

def passes (x y : Axis) (ps : Table) : Bool :=
  fits y ps && fits x (flip (rows y ps)) && (rows x (flip (rows y ps))).all good

theorem val_good {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ps : Table) (hp : ps.all good = true) : 0 ≤ val u v ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [List.all_cons, Bool.and_eq_true] at hp
    exact add_nonneg (ev_nonneg hv p hp.1) (mul_nonneg hu (ih hp.2))

theorem sound (s t : Axis) (ps : Table) {x y : ℝ}
    (hx : s.contains x) (hy : t.contains y) (ht : passes s t ps = true) :
    0 ≤ val x y ps := by
  simp only [passes,Bool.and_eq_true] at ht
  apply rows_nonneg t hy ps ht.1.1 x
  intro v hv
  rw [← val_flip]
  apply rows_nonneg s hx _ ht.1.2
  exact fun u hu => val_good hv hu _ ht.2

end BoundaryArea.Cert
