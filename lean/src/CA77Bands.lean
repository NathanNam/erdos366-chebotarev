import BZ77Finish
namespace Erdos366.CoordinateGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Set Erdos366.QuotientTerm Erdos366.DriftGate
open OAI.NumberTheory.Beal.Cone
variable {β : Type}

def total (w : β → ℕ) : Tree β Unit → ℕ
  | .leaf _ i => w i
  | .node _ _ l r => total w l + total w r

def Included (w : β → ℕ) (S : β → Set ℝ) (t : Tree β Unit) (a b : ℝ) :=
  ∀ i, 0 < w i → ∀ q ∈ factors i t, ∀ z ∈ Icc a b, q*z ∈ S i

/-- Fill in the whole product of closed positive intervals, including
endpoints and degenerate bands. -/
theorem split_band {l u a b y : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (ha : 0 < a) (hab : a ≤ b) (hy : y ∈ Icc (l*a) (u*b)) :
    ∃ t ∈ Icc l u, ∃ x ∈ Icc a b, y = t*x := by
  have hu := hl.trans_le hlu
  by_cases h : y ≤ u*a
  · exact ⟨y/a,⟨(le_div_iff₀ ha).mpr hy.1,(div_le_iff₀ ha).mpr h⟩,a,
      ⟨le_rfl,hab⟩,(div_mul_cancel₀ y ha.ne').symm⟩
  · exact ⟨u,⟨hlu,le_rfl⟩,y/u,
      ⟨(le_div_iff₀' hu).mpr (le_of_not_ge h),(div_le_iff₀' hu).mpr hy.2⟩,
      (mul_div_cancel₀ y hu.ne').symm⟩

theorem descend_band {w : β → ℕ} {S : β → Set ℝ} {s t : Tree β Unit}
    {l u a b : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hu : u ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) (inc : Included w S t a b)
    (step : ∀ i z, z ∈ Icc l u → ∀ q ∈ factors i s, z*q ∈ factors i t) :
    0 < l*a ∧ l*a ≤ u*b ∧ u*b ≤ b ∧ Included w S s (l*a) (u*b) := by
  refine ⟨mul_pos hl ha,mul_le_mul hlu hab ha.le (hl.le.trans hlu),
    mul_le_of_le_one_left (ha.le.trans hab) hu,?_⟩
  intro i wi q hq y hy
  obtain ⟨z,hz,x,hx,rfl⟩ := split_band hl hlu ha hab hy
  rw [← mul_assoc,mul_comm q z]
  exact inc i wi _ (step i z hz q hq) _ hx

theorem both_bands {w : β → ℕ} {S : β → Set ℝ} {l r : Tree β Unit}
    {J : Sector} {m : Unit} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : Erdos366.Nested.Shares (rootSector l) (rootSector r) J)
    (inc : Included w S (.node J m l r) a b) :
    let B := rootSector l
    let C := rootSector r
    let a₁ := (C.lo-J.hi)/(C.lo-B.lo)*a
    let b₁ := (C.hi-J.lo)/(C.hi-B.hi)*b
    let a₂ := (J.lo-B.hi)/(C.hi-B.hi)*a
    let b₂ := (J.hi-B.lo)/(C.lo-B.lo)*b
    (0 < a₁ ∧ a₁ ≤ b₁ ∧ b₁ ≤ b ∧ Included w S l a₁ b₁) ∧
    (0 < a₂ ∧ a₂ ≤ b₂ ∧ b₂ ≤ b ∧ Included w S r a₂ b₂) := by
  let B := rootSector l
  let C := rootSector r
  have lo (T : Sector) : T.lo ∈ T := Sector.mem_iff.mpr ⟨le_rfl,T.lt.le⟩
  have hi (T : Sector) : T.hi ∈ T := Sector.mem_iff.mpr ⟨T.lt.le,le_rfl⟩
  have lohi := extrema h (lo B) (hi J) (lo C)
  have hilo := extrema h (hi B) (lo J) (hi C)
  have left := h.2.2 _ (lo B) _ (hi J) _ (lo C)
  have right := h.2.2 _ (hi B) _ (lo J) _ (hi C)
  have u : (C.hi-J.lo)/(C.hi-B.hi) ≤ 1 := by
    rw [div_le_iff₀ (by linarith [h.1,h.2.1,J.lt,C.lt] : 0 < C.hi-B.hi)]
    linarith [h.1]
  have v : (J.hi-B.lo)/(C.lo-B.lo) ≤ 1 := by
    rw [div_le_iff₀ (by linarith [h.1,h.2.1,J.lt,B.lt] : 0 < C.lo-B.lo)]
    linarith [h.2.1]
  exact ⟨descend_band ((by norm_num : (0:ℝ)<1/3).trans_le left.1) lohi.1.2 u ha hab inc
    (fun _ z hz q hq => Or.inl ⟨z,hz,q,hq,rfl⟩),
    descend_band ((by norm_num : (0:ℝ)<1/3).trans_le right.2) hilo.2.2 v ha hab inc
    (fun _ z hz q hq => Or.inr ⟨z,hz,q,hq,rfl⟩)⟩

end
end Erdos366.CoordinateGate
