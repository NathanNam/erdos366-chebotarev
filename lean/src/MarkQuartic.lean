import MarkSeparate

/-! At least one real and at least one non-real quartic value in the
cover. To rule out all negative real roots, we evaluate the polynomial
at a carefully chosen positive argument and compare with its constant. -/
namespace Global366.Mark24
open Polynomial Read366
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {A : ℤ}

def quart (A : ℤ) (z : ℂ) : ℂ :=
  (z-1)*(z-9)^3-64*(A:ℂ)*z^3

theorem full_quart (A : ℤ) (u : ℂ) :
    FullPoly (A:ℂ) u = quart A (u^6) := by
  simp only [FullPoly,quart,←pow_mul]

theorem quart_cast (A : ℤ) (x : ℝ) :
    quart A (x:ℂ) = (((x-1)*(x-9)^3-64*(A:ℝ)*x^3:ℝ):ℂ) := by
  simp [quart]

private theorem big (hA : A ≤ -(2^60)) : (A:ℝ) ≤ -(2^60) := by exact_mod_cast hA

theorem real_quart (hA : A ≤ -(2^60)) :
    ∃ z : ℂ, quart A z = 0 ∧ conj z = z := by
  let f := fun x : ℝ => (x-1)*(x-9)^3-64*(A:ℝ)*x^3
  have lo : f (-1) ≤ 0 := by dsimp [f]; linarith only [big hA]
  have hi : 0 ≤ f 0 := by norm_num [f]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ)≤0)
    (show ContinuousOn f _ by unfold f; fun_prop) (show (0:ℝ) ∈ Set.Icc (f (-1)) (f 0) from ⟨lo,hi⟩)
  refine ⟨x,?_,Complex.conj_ofReal _⟩
  rw [quart_cast,Complex.ofReal_eq_zero]
  exact hx

private theorem real_negative (hA : A ≤ -(2^60)) {x : ℝ} (hx : quart A (x:ℂ)=0) :
    x < 0 := by
  rw [quart_cast,Complex.ofReal_eq_zero] at hx
  have hh : (x^2+18*x-27)^2 + 64*(-(A:ℝ)-1)*x^3 = 0 := by linear_combination hx
  by_contra! hn
  rcases hn.eq_or_lt with he|he
  · norm_num [←he] at hh
  have hp : 0 < -(A:ℝ)-1 := by linarith only [big hA]
  have ht : 0 < 64*(-(A:ℝ)-1)*x^3 := by positivity
  linarith only [hh,sq_nonneg (x^2+18*x-27),ht]

private theorem dip (hA : A ≤ -(2^60)) :
    ∃ x : ℝ, 0 < x ∧ ‖quart A (x:ℂ)‖ < ‖quart A 0‖ := by
  have ha : 1 < -(A:ℝ) := by linarith only [big hA]
  let x := (-(A:ℝ))⁻¹
  have hx : 0 < x := inv_pos.mpr (by linarith only [ha])
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ ha
  have he : (-(A:ℝ))*x=1 := mul_inv_cancel₀ (by linarith only [ha])
  have hn : (x-1)*(x-9)^3-64*(A:ℝ)*x^3 = (1-x)*(9-x)^3+64*x^2 := by
    linear_combination 64*x^2*he
  have hp : 0 < (1-x)*(9-x)^3+64*x^2 := by
    have hp1 : 0 < 1-x := by linarith only [hx1]
    have hp2 : 0 < 9-x := by linarith only [hx1]
    positivity
  have hle : (1-x)*(9-x)^3 ≤ (1-x)*9^3 := by
    have hp1 : 0 ≤ 1-x := by linarith only [hx1]
    have hp2 : 0 ≤ 9-x := by linarith only [hx1]
    gcongr; linarith only [hx]
  refine ⟨x,hx,?_⟩
  rw [quart_cast,hn,Complex.norm_real,Real.norm_of_nonneg hp.le,
    show quart A 0 = 729 by norm_num [quart],Complex.norm_ofNat]
  nlinarith only [hx,hx1,hle]

theorem nonreal_quart (hA : A ≤ -(2^60)) :
    ∃ z : ℂ, quart A z = 0 ∧ conj z ≠ z := by
  by_contra! hn
  let f : ℂ[X] := (X-1)*(X-9)^3-C (64*(A:ℂ))*X^3
  have hm : f.Monic := by unfold f; monicity!
  obtain ⟨T,hT⟩ := Fontaine93.indexProd f.roots rfl
  have hev (z : ℂ) : quart A z = ∏ i, (z-T i) := by
    rw [← hT, ← (IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hm]
    simp [f,quart]
  obtain ⟨x,hx,he⟩ := dip hA
  apply he.not_ge
  rw [hev,hev,norm_prod,norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) ?_
  intro i _
  have hq : quart A (T i) = 0 := by
    rw [hev]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hr := Complex.conj_eq_iff_re.mp (hn _ hq)
  have ht := real_negative hA (show quart A ((T i).re:ℂ)=0 by rw [hr,hq])
  rw [← hr,zero_sub,norm_neg,Complex.norm_real,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_of_nonpos ht.le,Real.norm_of_nonneg (by linarith only [hx,ht])]
  linarith only [hx]
end
end Global366.Mark24
#print axioms Global366.Mark24.real_quart
#print axioms Global366.Mark24.nonreal_quart
