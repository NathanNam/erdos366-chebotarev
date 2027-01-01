import SK172End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

omit [IsGalois ℚ E] in
/-- Residue classes modulo any integer above twice the house radius
separate the admissible outputs. -/
theorem extraResidue {x y : 𝓞 E} {r : ℝ} {m : ℕ}
    (hm : 2 * Real.exp r < m)
    (hx : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ (x : E)‖ ≤ Real.exp r)
    (hy : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ (y : E)‖ ≤ Real.exp r)
    (he : modO m x = modO m y) : x = y := by
  obtain ⟨z,hz⟩ := modO_eq_zero.mp (show modO m (x-y) = 0 by rw [map_sub, he, sub_self])
  by_contra hxy
  have hn : z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hz
    exact hxy (sub_eq_zero.mp hz)
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm hn
  have heq : σ (x : E) - σ (y : E) = (m:ℂ) * σ (z : E) := by
    rw [← map_sub]
    change σ ((x-y : 𝓞 E) : E) = _
    rw [hz]
    simp
  have hp := (norm_sub_le (σ (x:E)) (σ (y:E))).trans
    (add_le_add (hx σ.toRatAlgHom) (hy σ.toRatAlgHom))
  rw [heq, norm_mul, Complex.norm_natCast] at hp
  have hi := (le_mul_of_one_le_right (Nat.cast_nonneg m) hσ).trans hp
  linarith

omit [IsGalois ℚ E] in
/-- Bound the entire vector range, with one finite reduction per
unprimed coordinate. The number of possible assignments need not be
bounded and the change of basis does not enter. -/
theorem extraRange {X I : Type} [Finite X] [Nonempty X] [Fintype I]
    (v : X → I → 𝓞 E) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x i (σ : E →ₐ[ℚ] ℂ), ‖σ (v x i : E)‖ ≤ Real.exp r) :
    Real.log (Set.range v).ncard ≤ Fintype.card I * (Module.finrank ℚ E : ℝ) * (r + 3) := by
  let m : ℕ := ⌊2 * Real.exp r⌋₊ + 1
  have hm : 2 * Real.exp r < m := by
    dsimp [m]
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  have hm' : Real.log m ≤ r + 3 := by
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    dsimp [m]
    rw [Nat.cast_add, Nat.cast_one]
    have he := Real.one_le_exp_iff.mpr hr
    nlinarith [Nat.floor_le (by positivity : 0 ≤ 2 * Real.exp r),
      Real.add_one_le_exp 3]
  let f : Set.range v → I → ModO E m := fun x i => modO m (x.val i)
  have hf : Function.Injective f := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ he
    exact Subtype.ext (funext fun i => extraResidue hm (h x i) (h y i) (congrFun he i))
  rw [← Nat.card_coe_set_eq]
  refine (Real.log_le_log (by exact_mod_cast Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf))).trans ?_
  rw [Nat.card_fun, ModO.card, Nat.card_eq_fintype_card, Nat.cast_pow, Nat.cast_pow,
    Real.log_pow, Real.log_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hm' (by positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extraResidue
#print axioms Erdos366.Skeleton.Neutral.extraRange
