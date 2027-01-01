import SK230Lift
import SK230Slope
import SK230Tel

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



open scoped BigOperators
open WindowPrice
variable {C : Type} [Fintype C] (p : Plan d G) (j : C → Alphabet d)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes)

omit [IsGalois ℚ E] in
theorem difference230 (Q : TestPrice E) {v : FinPlace E} {κ : ℝ} (hQ : Q.At v κ)
    (w : Fin p.A → ℝ) (l k : ℕ) :
    reserveError (restrictTo d p j) pr Q l k =
      discrepancy230 d p j pr Q w (l+k) - discrepancy230 d p j pr Q w l := by
  rw [observed230 _ pr l k Q hQ]
  have he := slope230 d p j pr w l k
  change _ - Fintype.card C * (Module.finrank ℚ E : ℝ) *
      Real.log ((modulus pr (l+k) : ℝ) / modulus pr l) *
      ((∑ a, ((G:ℝ)^250 - p.floor a)) / p.A) = _
  rw [← he]
  unfold discrepancy230
  ring

omit [IsGalois ℚ E] in
/-- Exact cancellation at any price in the system. There is no
change of scale in the sum. -/
theorem exact230 (Q : TestPrice E) {v : FinPlace E} {κ : ℝ} (hQ : Q.At v κ)
    (w : Fin p.A → ℝ) (k : ℕ) :
    let f := discrepancy230 d p j pr Q w
    prefixMean G (fun l => reserveError (restrictTo d p j) pr Q l k) =
      (∑ i ∈ Finset.range k, (f (G^40 + (i+1)) - f (i+1))) / (G:ℝ)^40 := by
  simp only [difference230 d p j pr Q hQ w]
  exact boundary230 _ _ _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.difference230
#print axioms Erdos366.Skeleton.Neutral.exact230
