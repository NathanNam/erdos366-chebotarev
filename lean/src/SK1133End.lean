import SK1132End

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


open Finset
open scoped BigOperators
variable {Λ F J : Type} [Field F] {I D : Λ → Type} {N : Λ → ℕ} {n m : ℕ}
    [Fintype Λ] [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    [NeZero m] (τ : F →+* ℂ) (ω : F)
    (z : Option (Layout1106 D N J n) → ℂ)
    (a : Λ) (W : Plan692 (I a) (D a) (N a))
set_option maxHeartbeats 1800000
set_option maxRecDepth 43000

theorem marginal1133 (ψ : (∀ a, Fin (N a) → Fin m) → J → F)
    (f : (I a → ℂ) → ℝ) :
    (𝔼 p : ∀ a, Fin (N a) → Fin m, f (rotate1128 τ (phase1132 ω p (ψ p)) z ∘
      some ∘ place1076 a ∘ align1074 W)) =
    𝔼 t : Fin W.bs.length → Fin m,
      f (phase653 W.labels (τ ω) t * (z ∘ some ∘ place1076 a ∘ align1074 W)) := by
  simp only [track1132]
  let g := fun t : Fin (N a) → Fin m =>
    f (phase653 W.labels (τ ω) (t ∘ Fin.cast W.len) *
      (z ∘ some ∘ place1076 a ∘ align1074 W))
  refine (expect_pi_eval (X:=fun a => Fin (N a) → Fin m) a g).trans ?_
  symm
  refine Fintype.expect_equiv (Equiv.arrowCongr (finCongr W.len) (Equiv.refl (Fin m)))
    _ _ fun t => ?_
  have ht : (Equiv.arrowCongr (finCongr W.len) (Equiv.refl (Fin m)) t) ∘
      Fin.cast W.len = t := by
    funext j
    exact congrArg t ((finCongr W.len).symm_apply_apply j)
  unfold g
  rw [ht]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.marginal1133
