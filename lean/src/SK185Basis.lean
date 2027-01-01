import SK185Select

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

open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open Finset
variable (W : Matrix (Fin N) A (𝓞 E)) (U : Matrix (Fin N) B (𝓞 E)) (mark : A → Prop)
    (H : ℝ) (h : Fin N → ℝ)

omit [Fintype B] in
/-- Keep exactly the weights supplied by the proved matching lemma.
Replace the witness at each first index without altering any gain. -/
theorem basis185 {X : ℝ} (hx : 2 ≤ X) (hN : (N:ℝ) ≤ X) (k : ℕ)
    (hW : ∀ i j, box185 (X^k) (W i j : E)) (hU : ∀ i j, box185 (X^k) (U i j : E))
    {p : ℕ} (hs : ∀ z : E, box185 (X^(2*degree185 k (Fintype.card (A ⊕ Fin N))+1)) z → safe p z)
    (ha : StrictAnti h) (hh : ∀ i, 0 < h i ∧ h i < H) :
    ∃ (v : Module.Basis (Fin N) E (Fin N → E)) (w : Fin N → ℝ),
    (∀ i, Erdos366.Skeleton.Depths.first (v i) i ∧ h i ≤ w i ∧ w i ≤ H ∧
      v i ∈ forward (marked185 W mark) H h (w i) ∧
      v i ∈ Erdos366.Skeleton.Depths.reverse E H h (H - h i) ∧
      0 ≤ (w i - h i)/2 ∧ (w i - h i)/2 ≤ H/2) ∧
    (∑ i, (w i - h i)/2) = (∑ j ∈ pivots (marked185 W mark), (H - h j))/2 ∧
    (∀ i, h i < w i → (∀ j, safe p (v i j)) ∧ forwardUse p W U mark h (w i) (v i)) ∧
    ∀ i j, box185 (X^(degree185 k (Fintype.card (A ⊕ Fin N)))) (v i j) := by
  obtain ⟨v,w,hv,he⟩ := matchAll179 E N (marked185 W mark) H h ha hh
  choose y hy using fun i => select185 W U mark h hx hN k hW hU hs
    (hv i).2.2.1 (hv i).2.1 (v i) (hv i).2.2.2.1 (hv i).1
  obtain ⟨v',hv'⟩ := startBasis179 y fun i => (hy i).1
  refine ⟨v',w,fun i => ?_,he,fun i => ?_,fun i => ?_⟩
  · rw [hv']
    exact ⟨(hy i).1,(hv i).2.1,(hv i).2.2.1,(hy i).2.1,
      availableReverse179 H h ha _ i (hy i).1,(hv i).2.2.2.2.2⟩
  · rw [hv']
    exact (hy i).2.2.2
  · rw [hv']
    exact (hy i).2.2.1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.basis185
