import SK1635End
import SK1633End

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


open Global366.GainLink.Packet
open scoped NumberField BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 440000
set_option maxRecDepth 14000

theorem charge1642 {A : Type} [Fintype A] [DecidableEq A]
    (sys : WindowPrice.System E) (pr : Finset Nat.Primes)
    (u u₀ : Readings E A G) (hs : u = u₀) (l : ℕ) (H b : ℝ) :
    shiftCost187 u sys pr l (H/2) = shiftCost187 u₀ sys pr l (H/2) ∧
    increment (shiftObs187 u (H/2)) sys pr l (1 : Matrix A A (𝓞 E)) (fun _ => b) =
      increment (shiftObs187 u₀ (H/2)) sys pr l (1 : Matrix A A (𝓞 E)) (fun _ => b) ∧
    ∀ {v : FinPlace E} {κ : ℝ} (W : ScaledModel v κ),
      ((base u pr l + extension u (1 : Matrix A A (𝓞 E)) (fun _ => H/2)).read W).cost =
        ((base u₀ pr l + extension u₀ (1 : Matrix A A (𝓞 E)) (fun _ => H/2)).read W).cost := by
  subst u
  exact ⟨rfl,rfl,fun _ => rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.charge1642
