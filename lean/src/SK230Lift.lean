import SK230Modular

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
variable {C : Type} [Fintype C] (r : Readings E C G) (pr : Finset Nat.Primes)
  (l k : ℕ)

omit [IsGalois ℚ E] in
theorem lift230 {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) :
    (base r pr l + deeper r pr l k).read Z =
      (base r pr (l+k)).read Z := by
  have hp : (prefixes r pr l).read Z ≤ (prefixes r pr (l+k)).read Z := by
    simp only [prefixes,Test.read_sum,Test.read_tap]
    refine Finset.sup_mono_fun fun a _ => Finset.sup_mono_fun fun b _ =>
      Finset.sup_mono_fun fun c _ => ?_
    exact Read.tapMod_dvd (c := .full r.out) (r.typed a b c) (dividesLater pr l k)
  rw [Test.read_add,deeper230]
  simp only [base,Test.read_add]
  rw [sup_right_comm _ _ ((prefixes r pr (l+k)).read Z),sup_assoc _ _ ((prefixes r pr (l+k)).read Z),
    sup_eq_right.mpr hp]

omit [IsGalois ℚ E] in
theorem observed230 (Q : TestPrice E) {v : FinPlace E} {κ : ℝ} (hQ : Q.At v κ) :
    reserveError r pr Q l k =
      observedBase r pr Q (l+k) - observedBase r pr Q l -
      Fintype.card C * (Module.finrank ℚ E : ℝ) *
        Real.log ((modulus pr (l+k) : ℝ) / modulus pr l) *
        ((∑ a, ((G:ℝ)^250 - r.floor a)) / r.A) := by
  have hh := hQ.cost_congr (lift230 r pr l k)
  simp only [reserveError,observedBase,hh,← sub_div,sub_sub_sub_cancel_right]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lift230
#print axioms Erdos366.Skeleton.Neutral.observed230
