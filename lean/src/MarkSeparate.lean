import MarkGram

/-! Quantitative separation of the small and large branches, uniqueness of
the oriented root from its projective mark, and orthogonality. -/
namespace Global366.Mark24
open Read366
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000
variable {Z W U V : ℂ} {A : ℤ}

theorem root_bounds (hA : 2^60 ≤ A.natAbs) (hu : FullPoly (A:ℂ) U=0) :
    1 ≤ 64*(A.natAbs:ℝ)*‖U‖^18 ∧
      (‖U‖ ≤ 1/8 ∨ (A.natAbs:ℝ)/32 ≤ ‖U‖^6) := by
  have ha : Weighted93.Y ≤ (A.natAbs:ℝ) := by unfold Weighted93.Y; exact_mod_cast hA
  have hx : U ≠ 0 := by
    intro eq
    rw [eq] at hu
    norm_num [FullPoly] at hu
  have hc : ‖64*(A:ℂ)‖ = 64*(A.natAbs:ℝ) := by rw [norm_mul]; simp
  have hh : (U^6-1)*(U^6-9)^3 = (64*(A:ℂ))*(U^6)^3 := by
    rw [← pow_mul]
    exact sub_eq_zero.mp hu
  have hr := Weighted93.radius_of_root (pow_ne_zero 6 hx) hc hh
  rw [norm_pow] at hr
  rcases le_or_gt (‖U‖^6) 1 with h|h
  · obtain ⟨hs,hl⟩ := Weighted93.small ha hr h
    rw [←pow_mul] at hs hl
    refine ⟨hl,.inl ?_⟩
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 18≠0)).mp
      (hs.trans (by norm_num [Weighted93.Y]))
  · refine ⟨?_,.inr (Weighted93.large ha hr h).1⟩
    have h1 : 1 ≤ ‖U‖^18 := by
      have ht := one_le_pow₀ h.le (n:=3)
      rw [←pow_mul] at ht
      exact ht
    exact one_le_mul_of_one_le_of_one_le
      (by unfold Weighted93.Y at ha; linarith only [ha]) h1

theorem root_split (hA : 2^60 ≤ A.natAbs) (hu : FullPoly (A:ℂ) U=0) :
    ‖U‖ ≤ 1/8 ∨ 512 ≤ ‖U‖ := by
  rcases (root_bounds hA hu).2 with h|h
  · exact .inl h
  · have ha : (2:ℝ)^60 ≤ (A.natAbs:ℝ) := by exact_mod_cast hA
    exact .inr ((pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) (by decide : 6≠0)).mp
      (le_trans (by linarith only [ha]) h))

private theorem large_product {a x y : ℝ} (ha : 2^60 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : a/32 ≤ x^6) (h' : 1 ≤ 64*a*y^18) : 32 ≤ x*y := by
  have hp : 0 < a := by linarith only [ha]
  apply (pow_le_pow_iff_left₀ (by norm_num) (mul_nonneg hx hy) (by decide : 18 ≠ 0)).mp
  apply (mul_le_mul_iff_right₀ (show 0 < 64*a by positivity)).mp
  calc
    64*a*32^18 ≤ (a/32)^3 := by
      have hsq : ((2:ℝ)^60)^2 ≤ a^2 := by gcongr
      have ht := mul_le_mul_of_nonneg_left hsq hp.le
      linarith only [hp,ht]
    _ ≤ (x^6)^3 := by gcongr
    _ ≤ (x^6)^3*(64*a*y^18) := le_mul_of_one_le_right (by positivity) h'
    _ = 64*a*(x*y)^18 := by ring

theorem product_gap (hA : 2^60 ≤ A.natAbs)
    (hu : FullPoly (A:ℂ) U=0) (hv : FullPoly (A:ℂ) V=0) :
    ‖U‖*‖V‖ ≤ 1/64 ∨ 32 ≤ ‖U‖*‖V‖ := by
  obtain ⟨h1,hs⟩ := root_bounds hA hu
  obtain ⟨h2,ht⟩ := root_bounds hA hv
  have ha : (2:ℝ)^60 ≤ (A.natAbs:ℝ) := by exact_mod_cast hA
  rcases hs with hs|hs
  · rcases ht with ht|ht
    · exact .inl (le_trans (show ‖U‖*‖V‖ ≤ 1/8*(1/8:ℝ) by gcongr) (by norm_num))
    · rw [mul_comm]
      exact .inr (large_product ha (norm_nonneg _) (norm_nonneg _) ht h1)
  · exact .inr (large_product ha (norm_nonneg _) (norm_nonneg _) hs h2)

theorem product_ne_one (hA : 2^60 ≤ A.natAbs)
    (hu : FullPoly (A:ℂ) U=0) (hv : FullPoly (A:ℂ) V=0) :
    ‖U‖ * ‖V‖ ≠ 1 := by
  rcases product_gap hA hu hv with h|h <;> linarith only [h]

theorem same_ne_zero (hA : 2^60 ≤ A.natAbs) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:ℂ) U=0) (hv : FullPoly (A:ℂ) V=0) :
    markGram Z U Z V ≠ 0 := by
  rw [same_gram hz]
  refine mul_ne_zero (by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)) ?_
  intro hh
  have ht : conj U * V = -1 := by linear_combination hh
  have he := congrArg norm ht
  rw [norm_mul,Complex.norm_conj,norm_neg,norm_one] at he
  exact product_ne_one hA hu hv he

theorem roots_differ (hz : Z^2+Z+1=0) : Z-Z^2 ≠ 0 := by
  intro he
  have h : 2*Z+1=0 := by linear_combination hz+he
  have h' : (3:ℂ)=0 := by linear_combination 4*hz-(2*Z+1)*h
  norm_num at h'

theorem root_cases (hz : Z^2+Z+1=0) (hw : W^2+W+1=0) : W=Z ∨ W=Z^2 := by
  have h : (W-Z)*(W+Z+1)=0 := by linear_combination hw-hz
  rcases mul_eq_zero.mp h with h|h
  · exact .inl (sub_eq_zero.mp h)
  · right
    linear_combination h-hz

theorem injective_mark (hA : 2^60 ≤ A.natAbs) (hz : Z^2+Z+1=0) (hw : W^2+W+1=0)
    (hu : FullPoly (A:ℂ) U=0) (hv : FullPoly (A:ℂ) V=0)
    (he : (1-U)*(W-W^2*V)=(1-V)*(Z-Z^2*U)) : Z=W ∧ U=V := by
  rcases root_cases hz hw with rfl|rfl
  · refine ⟨rfl,?_⟩
    have h : (W-W^2)*(U-V)=0 := by linear_combination -he
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (roots_differ hz))
  · have h4 : (Z^2)^2=Z := by linear_combination Z*(Z-1)*hz
    rw [h4] at he
    have h : (Z-Z^2)*(U*V-1)=0 := by linear_combination he
    have ht := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (roots_differ hz))
    have e := congrArg norm ht
    rw [norm_mul,norm_one] at e
    exact (product_ne_one hA hu hv e).elim

theorem orthogonal_iff (hA : 2^60 ≤ A.natAbs) (hz : Z^2+Z+1=0) (hw : W^2+W+1=0)
    (hu : FullPoly (A:ℂ) U=0) (hv : FullPoly (A:ℂ) V=0) :
    markGram Z U W V=0 ↔ W=Z^2 ∧ V= -conj U := by
  rcases root_cases hz hw with rfl|rfl
  · simp [same_ne_zero hA hz hu hv,show W ≠ W^2 from sub_ne_zero.mp (roots_differ hz)]
  · simp [opposite_zero hz]

end
end Global366.Mark24

#print axioms Global366.Mark24.root_bounds
#print axioms Global366.Mark24.root_split
#print axioms Global366.Mark24.product_gap
#print axioms Global366.Mark24.product_ne_one
#print axioms Global366.Mark24.same_ne_zero
#print axioms Global366.Mark24.injective_mark
#print axioms Global366.Mark24.orthogonal_iff
