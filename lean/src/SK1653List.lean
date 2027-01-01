import SK1653Pivot
import SK185Compose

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


open Erdos366.BatchGate Erdos366.RingGate
open Finset
omit [IsGalois ℚ E]
variable {N : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

theorem blankOnly1653 (v : FinPlace E) (R : Matrix (Fin N) (Fin N) (𝓞 E))
    {A : Type} (M : Matrix (Fin N) A (𝓞 E))
    {r : Fin N → rf186 v} (hr : r ∈ residueSubspace v R) (c : A) :
    (∑ i, r i * residueMap v ((R*M) i c)) = 0 := by
  simp only [Matrix.mul_apply,map_sum,map_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  simp only [← mul_assoc,← Finset.sum_mul,annihilates1653 v R hr,zero_mul]

def attached1653 (v : FinPlace E) (M : Matrix (Fin N) (Letters X Y) (𝓞 E))
    (R : Matrix (Fin N) (Fin N) (𝓞 E)) (U : Matrix (Fin N) (Extra X) (𝓞 E))
    (H : ℝ) (h : Fin N → ℝ) (j : Fin N)
    (b : Module.Basis (Fin N) (rf186 v) (Fin N → rf186 v)) (w : Fin N → ℝ) : Prop :=
  let A := appendCols ((R*M).submatrix id (Sum.inr : Tail X Y → Letters X Y)) U
  (∀ i, first (b i) i ∧ h i ≤ w i ∧ w i ≤ H ∧
    b i ∈ forward (residueSubspace v R) H h (w i) ∧
    b i ∈ reverse (rf186 v) H h (H - h i) ∧
    0 ≤ (w i - h i)/2 ∧ (w i - h i)/2 ≤ H/2) ∧
  (∑ i, (w i - h i)/2) = (H - h j)/2 ∧
  (∑ i ∈ univ.filter (fun i => h i < w i), (w i - h i)/2) = (H - h j)/2 ∧
  LinearIndependent (rf186 v) (fun i c => ∑ k, b i k * residueMap v (A k c))

theorem list1653 {a : X → ℝ} {D₀ bound err : ℝ}
    {M : Matrix (Fin N) (Letters X Y) (𝓞 E)} {q : Fin N → ℕ}
    {R : Matrix (Fin N) (Fin N) (𝓞 E)} {U : Matrix (Fin N) (Extra X) (𝓞 E)}
    {T : Matrix (Fin N ⊕ Extra X) (Letters X Y ⊕ Extra X) (𝓞 E)}
    (hq : admissiblePrimes E G q) (ht : retained1594 G a D₀ bound err M q R U T)
    (H : ℝ) (h : Fin N → ℝ) (ha : StrictAnti h) (hh : ∀ i, 0 < h i ∧ h i < H)
    (j : Fin N) (v : PPlace E (q j)) :
    ∃ b w, attached1653 v.val M R U H h j b w := by
  obtain ⟨_,hl,hd,_,_,_,_,_,hfull⟩ := ht
  obtain ⟨b,w,hb,hs⟩ := matchAll179 _ _ (residueSubspace v.val R) H h ha hh
  rw [pivot1653 R q hq hl hd j v,sum_singleton] at hs
  refine ⟨b,w,hb,hs,?_,?_⟩
  · rw [← hs]
    refine sum_subset (filter_subset _ _) ?_
    intro i hi hi'
    have he : h i = w i := le_antisymm (hb i).2.1
      (le_of_not_gt fun h' => hi' (mem_filter.mpr ⟨hi,h'⟩))
    rw [he,sub_self,zero_div]
  · let A := appendCols ((R*M).submatrix id (Sum.inr : Tail X Y → Letters X Y)) U
    have hf : fullAt v.val A := (hfull j v).1
    exact composed185 b (fun i c => residueMap v.val (A i c)) hf

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.blankOnly1653
#print axioms Erdos366.Skeleton.Neutral.attached1653
#print axioms Erdos366.Skeleton.Neutral.list1653
