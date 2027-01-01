import SK260Window
import SK244End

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


open Finset PowerPrice
open scoped BigOperators
attribute [local instance] Cone.costs
variable (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L)
variable {X J : Type} {A : Env X} [Fintype X] [Nonempty X] [Fintype J]
  (R : WindowPrice.Mux E A J (Fin 2) 1)
local notation "ι₀" => algebraMap E (AlgebraicClosure E)
variable (D : PairData181)
local notation "U₀" => system196 D ι₀ (embedding196 E)
set_option maxHeartbeats 9000000

omit [IsGalois ℚ E] [Nonempty X] [Fintype J] in
theorem mean260 (g : Gal(E/ℚ))
    (input : (Fin (batch G) × (p.pkt a (.inl (.inl i))).Ω) ≃ X)
    (h₀ : ∀ k r, ((R.win 0).x (input (k,r)) : E) = g (sample244 d p a i l k r)) :
    (𝔼 φ : E →+* ℂ, 𝔼 s : X, ‖φ ((R.win 0).x s : E)‖^2) + 1 ≤
      Real.sqrt (1+(rmsCap d p a i l)^2) ^ 2 := by
  have per (φ : E →+* ℂ) :
      (𝔼 s : X, ‖φ ((R.win 0).x s : E)‖^2) =
        (𝔼 k, 𝔼 r, ‖φ (g (sample244 d p a i l k r))‖^2) := by
    refine (Fintype.expect_equiv input.symm _
      (fun kr => ‖φ (g (sample244 d p a i l kr.1 kr.2))‖^2) (fun s => ?_)).trans ?_
    · rw [← h₀, Equiv.apply_symm_apply]
    · rw [← univ_product_univ, expect_product]
  simp_rw [per]
  rw [Real.sq_sqrt (by positivity),add_comm]
  exact add_le_add le_rfl (rms244 d p a i l g)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mean260
