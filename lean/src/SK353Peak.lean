import SK352Stamp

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station Finset
set_option maxHeartbeats 1200000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)

abbrev Tests353 (E : Type) [Field E] [NumberField E] (M n : ℕ) :=
  Aut E × (E →ₐ[ℚ] ℂ) × Code352 M × Fin (12228*n)

def rate353 (E : Type) [Field E] [NumberField E] (M : ℕ) :=
  Fintype.card (Aut E) * Fintype.card (E →ₐ[ℚ] ℂ) * Fintype.card (Code352 M) * 12228

omit [IsGalois ℚ E] in
theorem count353 (M n : ℕ) :
    Fintype.card (Tests353 E M n) = rate353 E M * n := by
  simp only [Tests353,Fintype.card_prod,Fintype.card_fin,rate353,mul_assoc]

def freq353 (X : ℝ) (s : Code352 M) : ℝ :=
  if h : ∃ u : ℝ, 0 < u ∧ stamp352 T g X u = s then h.choose else 1

omit [IsGalois ℚ E] in
theorem pos353 (X : ℝ) (s : Code352 M) : 0 < freq353 T g X s := by
  unfold freq353
  split
  · rename_i h
    exact h.choose_spec.1
  · exact one_pos

omit [IsGalois ℚ E] in
theorem stamp353 (hu : 0 < u) (X : ℝ) :
    stamp352 T g X (freq353 T g X (stamp352 T g X u)) = stamp352 T g X u := by
  have h : ∃ v : ℝ, 0 < v ∧ stamp352 T g X v = stamp352 T g X u := ⟨u,hu,rfl⟩
  rw [freq353,dite_eq_left h]
  exact h.choose_spec.2

omit [IsGalois ℚ E] in
theorem peak353 (Y : Sheet T P (dyad (2*n))) (hn : 0 < n) (X u : ℝ) :
    (univ.sup (fun i => Y.sourceOrders X i g u)) ≤ 12228*n := by
  have h := (tree_linear hn (show 0 < 2 by decide) (le_refl (2*n))).1
  apply Finset.sup_le
  intro i _
  exact (Y.peak X i g u).trans ((Nat.mul_le_mul_left _ h).trans
    (by rw [← mul_assoc];exact le_rfl))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Tests353
#print axioms Erdos366.Skeleton.Neutral.rate353
#print axioms Erdos366.Skeleton.Neutral.count353
#print axioms Erdos366.Skeleton.Neutral.freq353
#print axioms Erdos366.Skeleton.Neutral.pos353
#print axioms Erdos366.Skeleton.Neutral.stamp353
#print axioms Erdos366.Skeleton.Neutral.peak353
