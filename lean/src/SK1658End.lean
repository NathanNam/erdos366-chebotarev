import SK1657End
import SK1654End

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


open WindowPrice Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
open Erdos366.MixedGate Erdos366.TwoCuts Erdos366.FixedTaps
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
omit [IsGalois ℚ E]
variable {C : Type} [Fintype C] (r : Readings E C G)
  (pr : Finset Nat.Primes) (l : ℕ) {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
local notation "Id₁" => (1 : Matrix C C (𝓞 E))

theorem bill1658 (s : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Asymptotic.const Z.U (normalizer r *
      charge1646 Z.testPrice (shiftObs187 r s) pr l Id₁ (fun _ => b)) =
      ((base (shiftObs187 r (s+b)) pr l).read Z).cost -
        ((base (shiftObs187 r s) pr l).read Z).cost := by
  have hn : 0 < normalizer r :=
    mul_pos (mul_pos (Nat.cast_pos.mpr r.many) (batch_pos G)) r.out.mass_pos
  unfold charge1646
  rw [show normalizer (shiftObs187 r s) = normalizer r from rfl,
    mul_div_cancel₀ _ hn.ne',map_sub,Z.const_testPrice,Z.const_testPrice,raised1657 r pr l Z s hb]
  rfl

theorem gain1658 (P W : Read Z.series (fun _ => r.env)) {c a : Family r.Ω} {e : ℝ}
    (hp : P.Realizes (fun i => a (Z.series.lab i)))
    (hc : (r.background.read Z).Realizes (fun i => c (Z.series.lab i)))
    (cover : Covers Z r.env c a e)
    (s b : ℝ) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (o : cells229 r C ≃ Fin (Fintype.card (cells229 r C))) (u : cells229 r C → ℝ)
    (anti : Antitone (fun i => r.floor (o.symm i).1.1 + (s+b)))
    (step : ∀ i : cells229 r C, ∀ R : Read Z.series (fun _ => r.env),
      P ≤ R → W ≤ R → r.markers.read Z ≤ R → (prefixes r pr l).read Z ≤ R →
      (row229 r Id₁ i).read Z (r.floor i.1.1 + s) ≤ R →
      (∀ j, o j < o i → (row229 r Id₁ j).read Z (r.floor i.1.1 + (s+b)) ≤ R) →
      (R ⊔ (row229 r Id₁ i).read Z (r.floor i.1.1 + (s+b))).cost - R.cost ≤
        Asymptotic.const Z.U (u i)) :
    let B := (middle1638 r pr l s).read Z
    Asymptotic.const Z.U (normalizer r *
      charge1646 Z.testPrice (shiftObs187 r s) pr l Id₁ (fun _ => b) -
        ((∑ i, u i) + (e+e))) ≤ (B ⊔ W).cost - B.cost := by
  intro B
  let D := r.markers + prefixes r pr l
  let f := fun t (i : cells229 r C) => r.floor i.1.1 + t
  have le : f s ≤ f (s+b) := fun _ => add_le_add_right (le_add_of_nonneg_right hb) _
  have hw := attached1654 Z P (r.background.read Z) (row229 r Id₁) (f s) (f (s+b))
    o u hp hc cover D W le anti (by
      intro i R p w hd
      unfold D at hd
      rw [Test.read_add,sup_le_iff] at hd
      exact step i R p w hd.1 hd.2)
  unfold D f at hw
  rw [shifted1657 r pr l Z (s+b),shifted1657 r pr l Z s] at hw
  unfold B
  rw [map_sub,bill1658 r pr l Z s hb,mid1657 r pr l Z hs,sub_right_comm]
  exact sub_le_sub (sub_le_comm.mp hw) le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bill1658
#print axioms Erdos366.Skeleton.Neutral.gain1658
