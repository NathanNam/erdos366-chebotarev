import SK1598Exact
import SK1590End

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


set_option maxHeartbeats 250000
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (q : ∀ G : ℕ, Fin (G^2) → Plan d G)

omit [IsGalois ℚ E] in
theorem upper1598
    (h : candidateUpper1529 d sys p₀ pr cap (fun G j => XZ d (q G j))) :
    (∀ G j, separates d (separated1598 d (q G j))) ∧
    candidateUpper1529 d sys p₀ pr cap (fun G j => XZ d (separated1598 d (q G j))) ∧
    candidateUpper d sys p₀ pr cap (fun G j => XZ d (separated1598 d (q G j)))
    := by
  have upper : candidateUpper1529 d sys p₀ pr cap
      (fun G j => XZ d (separated1598 d (q G j))) := by
    intro ε he
    filter_upwards [h ε he] with G hu j M hm hb u ha hh
    exact (discrepancy1598 d (q G j) sys pr p₀ M u).le.trans (hu j M hm hb u ha hh)
  exact ⟨fun G j => separates1598 d (q G j),upper,restrict1529 d sys p₀ pr cap _ upper⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.upper1598
