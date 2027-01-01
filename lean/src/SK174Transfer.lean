import SK174Capacity
import SK174Mix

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

open WindowPrice
variable {C : Type} [Fintype C]

omit [IsGalois ℚ E] in
/-- Work at one prefix. The warm background at the retained depth is
exactly s times the cold background at full depth. -/
theorem transfer89 (a : Plan d G) (j : C → Alphabet d) (sys : WindowPrice.System E)
    (pr : Finset Nat.Primes) (l : ℕ) (v : FinPlace E) (m u : ℝ)
    (X : Test E (restrictTo d a j).env) (hg : 1 ≤ G)
    (hs : 0 ≤ usedFraction G m u) (hs' : usedFraction G m u ≤ 1)
    (ht : X.Taps)
    (hprior : -2 ≤ priorError d a sys pr l j)
    (hm : sys.C.cost (restrictTo d a j).markers / normalizer (restrictTo d a j) ≤
      reducedCapacity d a j pr l ((G:ℝ)^300) 0)
    (hp : sys.C.cost (prefixes (restrictTo d a j) pr l) / normalizer (restrictTo d a j) ≤
      reducedCapacity d a j pr l 0 ((G:ℝ)^250))
    (hx : sys.C.cost X / normalizer (restrictTo d a j) + 2 ≤ (G:ℝ)^110) :
    let r := restrictTo d a j
    reducedBound d a j sys pr l v m u (r.background + r.markers + prefixes r pr l + X) := by
  let r := restrictTo d a j
  let s := usedFraction G m u
  have hn : 0 < normalizer r :=
    mul_pos (mul_pos (Nat.cast_pos.mpr r.many) (batch_pos G)) r.out.mass_pos
  have hb : r.background.Taps := backgroundTaps89 d a j
  have hbs : (r.background.scale s).Taps := (Test.all_scale _ _ _).mpr hb
  have h₁ : m / (G:ℝ)^300 ≤ s := le_max_left _ _
  have h₂ : u / (G:ℝ)^250 ≤ s := le_max_right _ _
  have hw := div_le_div_of_nonneg_right
    (scaledRemainder89 r.background r.markers (prefixes r pr l) X sys v a.pos
      ht h₁ h₂ hs hs') hn.le
  simp only [add_div, mul_div_assoc] at hw
  have hy : reducedCapacity d a j pr l ((G:ℝ)^300) 0 +
      reducedCapacity d a j pr l 0 ((G:ℝ)^250) - 2 ≤
      sys.C.cost (r.background + r.markers + prefixes r pr l + X) / normalizer r -
        sys.C.cost r.background / normalizer r := by
    rw [← fullCapacity89]
    have hmono := sys.C_transfer.cost_le
      (t := r.background + r.markers + prefixes r pr l)
      (t' := r.background + r.markers + prefixes r pr l + X)
      (fun Z => by rw [Test.read_add _ _ X]; exact le_sup_left)
    unfold priorError priorCost at hprior
    rw [sub_div] at hprior
    have hdiv := div_le_div_of_nonneg_right hmono hn.le
    change -2 ≤ sys.C.cost (r.background + r.markers + prefixes r pr l) / normalizer r -
      sys.C.cost r.background / normalizer r - capacity d a pr j l at hprior
    linarith only [hdiv, hprior]
  change reducedCapacity d a j pr l m u -
    reducedMean r (sys.W v a.κ₀) pr l m u - s * (G:ℝ)^110 ≤
    Calibration.net r sys.C (r.background + r.markers + prefixes r pr l + X) -
      Calibration.net r (sys.W v a.κ₀) (r.background + r.markers + prefixes r pr l + X)
  unfold reducedMean Calibration.net
  rw [linearCapacity89 d a j pr l m u hg, sys.taps v a.pos hb,
    sys.taps v a.pos hbs, sys.C_scale_nonneg hs]
  simp only [sub_div, mul_div_assoc]
  exact budgetTransfer89 h₁ h₂ hs hm hp hx hy hw

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.transfer89
