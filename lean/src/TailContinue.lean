import TailRate
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.Convex

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Complex Filter Set DirichletCharacter MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- The open right half-plane punctured at 1, following TraceContinuation. -/
theorem joined_halfplane : IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  let A := {s : ℂ | 1 < s.re}
  let B := {s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}
  let C := {s : ℂ | 0 < s.re} ∩ {s : ℂ | s.im < 0}
  let D := {s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1}
  have hA : IsPreconnected A := (convex_halfSpace_re_gt 1).isPreconnected
  have hB : IsPreconnected B :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hC : IsPreconnected C :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hD : IsPreconnected D :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hAB := IsPreconnected.union (2+I) (by norm_num [A] : 2+I ∈ A)
    (by norm_num [B] : 2+I ∈ B) hA hB
  have hABC := IsPreconnected.union (2-I) (Or.inl (by norm_num [A]) : 2-I ∈ A ∪ B)
    (by norm_num [C] : 2-I ∈ C) hAB hC
  have h := IsPreconnected.union (1/2+I)
    (Or.inl (Or.inr (by norm_num [B,div_ofNat_re,div_ofNat_im])) : 1/2+I ∈ A ∪ B ∪ C)
    (by norm_num [D,div_ofNat_re,div_ofNat_im] : 1/2+I ∈ D) hABC hD
  have hset : A ∪ B ∪ C ∪ D = {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    ext s
    simp only [A,B,C,D,mem_union,mem_inter_iff,mem_ofPred_eq,ne_eq,Complex.ext_iff,one_re,one_im]
    constructor
    · rintro (((ha | ⟨h1,h2⟩) | ⟨h1,h2⟩) | ⟨h1,h2⟩) <;> constructor <;> first | linarith | rintro ⟨e,f⟩; linarith
    · rintro ⟨h1,h2⟩
      rcases lt_trichotomy s.re 1 with hr|hr|hr
      · exact Or.inr ⟨h1,hr⟩
      · rcases lt_trichotomy s.im 0 with hi|hi|hi
        · exact Or.inl (Or.inr ⟨h1,hi⟩)
        · exact (h2 ⟨hr,hi⟩).elim
        · exact Or.inl (Or.inl (Or.inr ⟨h1,hi⟩))
      · exact Or.inl (Or.inl (Or.inl hr))
  rwa [hset] at h

variable {q : ℕ} [NeZero q]

/-- Clear the L-function before applying the identity theorem. The resulting
identity holds at its zeros too. Only the possible pole at 1 is removed. -/
theorem continue_mul (χ : DirichletCharacter ℂ q) (F U : ℂ → ℂ) (A : ℂ)
    (hf : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ F s)
    (hu : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ U s)
    (h : ∀ s : ℂ, 1 < s.re → U s + A/(s-1) = -(logDeriv (LFunction χ) s) * F s)
    {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    (U s + A/(s-1)) * LFunction χ s = -deriv (LFunction χ) s * F s := by
  let D := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have ho : IsOpen D := (isOpen_lt continuous_const continuous_re).inter
    (isClosed_singleton (x := (1:ℂ))).isOpen_compl
  have hL : AnalyticOnNhd ℂ (LFunction χ) D :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_LFunction χ z (.inl hz.2)).differentiableWithinAt) ho
  have hleft : AnalyticOnNhd ℂ (fun z => (U z + A/(z-1)) * LFunction χ z) D := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) ho
    exact (((hu z hz.1).add ((differentiableAt_const A).div
      (differentiableAt_id.sub_const (1:ℂ)) (sub_ne_zero.mpr hz.2))).mul
      (hL z hz).differentiableAt).differentiableWithinAt
  have hright : AnalyticOnNhd ℂ (fun z => -deriv (LFunction χ) z * F z) D := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) ho
    exact ((hL.deriv z hz).differentiableAt.neg.mul (hf z hz.1)).differentiableWithinAt
  have hmem : (2:ℂ) ∈ D := by norm_num [D]
  refine hleft.eqOn_of_preconnected_of_eventuallyEq hright joined_halfplane hmem ?_
    (show s ∈ D from ⟨hs,h1⟩)
  have hn : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hn] with z hz
  change 1 < z.re at hz
  have hz1 : z ≠ 1 := by intro he; simp [he] at hz
  have hne := χ.LFunction_ne_zero_of_one_le_re (.inr hz1) hz.le
  rw [h z hz,logDeriv_apply]
  field_simp

/-- Almost everywhere on the critical line one can divide back by L. -/
theorem continue_eq (χ : DirichletCharacter ℂ q) (F U : ℂ → ℂ) (A : ℂ)
    (hf : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ F s)
    (hu : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ U s)
    (h : ∀ s : ℂ, 1 < s.re → U s + A/(s-1) = -(logDeriv (LFunction χ) s) * F s) :
    ∀ᵐ t : ℝ, U (center t) + A/(center t-1) =
      -(logDeriv (LFunction χ) (center t)) * F (center t) := by
  filter_upwards [L_ae χ] with t ht
  change LFunction χ (center t) ≠ 0 at ht
  have h0 : 0 < (center t).re := by norm_num [center]
  have h1 : center t ≠ 1 := by
    intro he
    have hre := congrArg Complex.re he
    norm_num [center] at hre
  apply mul_right_cancel₀ ht
  rw [continue_mul χ F U A hf hu h h0 h1,logDeriv_apply]
  field_simp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms joined_halfplane
#print axioms continue_mul
#print axioms continue_eq
