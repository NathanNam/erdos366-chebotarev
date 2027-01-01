import SK229Pure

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

/-- A single uniform thermal charge, independent of l. -/
def heat230 (v : FinPlace E) : ℝ :=
  let r := restrictTo d p j
  p.κ₀ * (r.markers.fee / v.place.weight) / normalizer r

omit [IsGalois ℚ E] in
theorem temperature230 (v : FinPlace E) (l : ℕ) :
    let r := restrictTo d p j
    |observedBase r pr (sys.W v p.κ₀) l - observedBase r pr sys.C l| ≤
      heat230 d p j v := by
  intro r
  have hb : r.background.Taps := backgroundTaps89 d p j
  have hm : r.markers.Pure := markersPure229 d p j
  have h1 : (prefixes r pr l).Taps := by
    simp only [prefixes,Test.Taps,Test.all_sum,Test.all_tap,implies_true]
  have h2 : (ground r).Taps := by
    simp only [ground,Test.Taps,Test.all_sum,Test.all_tap,implies_true]
  have hp : (base r pr l).Pure :=
    (Test.all_add ..).mpr ⟨(Test.all_add ..).mpr
      ⟨(Test.all_add ..).mpr ⟨hb.pure,hm⟩,h1.pure⟩,h2.pure⟩
  have he : (base r pr l).fee = r.markers.fee := by
    simp only [base,map_add,hb.fee,h1.fee,h2.fee,zero_add,add_zero]
  have ht := sys.pf_single v p.pos hp
  rw [he] at ht
  have hn : 0 < normalizer r :=
    mul_pos (mul_pos (Nat.cast_pos.mpr r.many) (batch_pos G)) r.out.mass_pos
  rw [abs_sub_comm,observedBase,observedBase,sys.taps v p.pos hb,← sub_div,
    sub_sub_sub_cancel_right, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (sys.dom v p.pos hp)) hn.le)]
  exact div_le_div_of_nonneg_right ht hn.le


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.heat230
#print axioms Erdos366.Skeleton.Neutral.temperature230
