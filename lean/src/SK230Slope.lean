import SK230Cap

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

/-- Prefix-independent weights w include the effects of all priming
positions. The same deduction applies to each selected letter. -/
def weight230 (w : Fin p.A → ℝ) (l : ℕ) (a : Fin p.A) : ℝ :=
  w a - Fintype.card C * (Module.finrank ℚ E : ℝ) * Real.log (modulus pr l)

def discrepancy230 (Q : TestPrice E) (w : Fin p.A → ℝ) (l : ℕ) : ℝ :=
  observedBase (restrictTo d p j) pr Q l - capacity d p pr j l -
    linear203 (weight230 d p (C := C) pr w l) 0 p.floor

omit [IsGalois ℚ E] in
theorem slope230 (w : Fin p.A → ℝ) (l k : ℕ) :
    (capacity d p pr j (l+k) + linear203 (weight230 d p (C := C) pr w (l+k)) 0 p.floor) -
      (capacity d p pr j l + linear203 (weight230 d p (C := C) pr w l) 0 p.floor) =
      Fintype.card C * (Module.finrank ℚ E : ℝ) *
        Real.log ((modulus pr (l+k) : ℝ) / modulus pr l) *
        ((∑ a, ((G:ℝ)^250 - p.floor a)) / p.A) := by
  have hi (i : ℕ) : (modulus pr i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (modulusPositive pr i)).ne'
  have ha : (p.A:ℝ) ≠ 0 := (Nat.cast_pos.mpr p.many).ne'
  rw [add_sub_add_comm,cap230 d p j pr l k,Real.log_div (hi _) (hi _)]
  simp only [linear203,zero_add,Fintype.expect_eq_sum_div_card,weight230,mul_sub,
    Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weight230
#print axioms Erdos366.Skeleton.Neutral.discrepancy230
#print axioms Erdos366.Skeleton.Neutral.slope230
