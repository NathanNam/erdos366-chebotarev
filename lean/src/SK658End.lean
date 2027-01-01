import SK651End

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Noise Finset
open scoped BigOperators
variable {F K : Type} [Field F] {η : F} {N : ℕ} {w : F}
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

theorem order658 (hη : IsPrimitiveRoot η 4) (τ : F →+* ℂ) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, τ (η^(σ i).val) = fourth i := by
  have hh := primitivePlace209 hη τ
  have hx : (τ η)^2 = (-1:ℂ) :=
    (IsPrimitiveRoot.pow (by decide : 0 < 4) hh (by decide : 4 = 2 * 2)).eq_neg_one_of_two_right
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans Complex.I_sq.symm) with hu|hu
  · refine ⟨Equiv.refl _,?_⟩
    intro i
    rw [map_pow,hu]
    fin_cases i <;> norm_num [fourth,pow_succ]
  · refine ⟨Equiv.swap 1 3,?_⟩
    intro i
    rw [map_pow,hu]
    have h₀ : (Equiv.swap (1:Fin 4) 3) 0 = 0 := by decide
    have h₂ : (Equiv.swap (1:Fin 4) 3) 2 = 2 := by decide
    fin_cases i <;> norm_num [fourth,h₀,h₂,pow_succ]

variable [Fintype K] [DecidableEq K]

theorem place658 (hη : IsPrimitiveRoot η 4) (τ : F →+* ℂ) (f : (K → ℂ) → ℝ) :
    (𝔼 c : K → Fin 4, f (fun i => τ (η^(c i).val))) =
      𝔼 c : K → Fin 4, f (fun i => fourth (c i)) := by
  obtain ⟨σ,hσ⟩ := order658 hη τ
  symm
  refine Fintype.expect_equiv (Equiv.arrowCongr (Equiv.refl K) σ) _ _ (fun c => ?_)
  exact congrArg f (funext fun i => (hσ (c i)).symm)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.order658
#print axioms Erdos366.Skeleton.Neutral.place658
