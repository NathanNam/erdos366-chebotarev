import SK174Transfer
import SK174Extra
import SK174Bill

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

variable {C D : Type} [Fintype C] [Fintype D]

omit [IsGalois ℚ E] in
/-- The proof needs only upper bounds on the increments. In particular M
can have arbitrary integral entries. The size of the matrix is absent
from the additional cost. -/
theorem applyDepth89 (a : Plan d G) (j : C → Alphabet d) (sys : WindowPrice.System E)
    (pr : Finset Nat.Primes) (l : ℕ) (v : FinPlace E) (m u : ℝ)
    (M : Matrix D C (𝓞 E)) (h : D → ℝ) (U B : ℝ)
    (hU : 0 < U) (hb : 0 < B) (hg : 1 ≤ G)
    (hu : 0 ≤ u) (hs : usedFraction G m u ≤ 1)
    (ht : heights d a B) (hf : ∀ i, a.floor i + U ≤ 2*(G:ℝ)^6)
    (hh : ∀ k, h k ≤ U)
    (hbudget : (2 * Fintype.card C * (Module.finrank ℚ E : ℝ) * (B+3)) *
      (G:ℝ)^106 + 2 ≤ (G:ℝ)^110)
    (he : -2 ≤ priorError d a sys pr l j) :
    reducedBound d a j sys pr l v m u
      (base (restrictTo d a j) pr l + extension (restrictTo d a j) M h) := by
  have hx := extraCost d a j sys M h B hb hg ht
    (fun i => (le_add_of_nonneg_right hU.le).trans (hf i))
    (fun i k => (add_le_add le_rfl (hh k)).trans (hf i))
  have hs0 : 0 ≤ usedFraction G m u := le_trans (div_nonneg hu (by positivity))
    (le_max_right _ _)
  rw [base,add_assoc _ (ground _) (extension _ _ _)]
  exact transfer89 d a j sys pr l v m u _ hg hs0 hs (extraTaps89 _ M h) he
    (markerCost89 d a j sys pr l) (prefixCost89 d a j sys pr l)
    ((add_le_add hx le_rfl).trans hbudget)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.applyDepth89
