import SK1653List
import CZ12Orbit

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

theorem action1653 (v : FinPlace E) {A : Type} (W : Matrix (Fin N) A (𝓞 E))
    (hf : fullAt v W) :
    Function.Injective (fun r : Fin N → rf186 v =>
      fun c => ∑ k, r k * residueMap v (W k c)) := by
  intro x y hxy
  funext i
  apply sub_eq_zero.mp
  refine Fintype.linearIndependent_iff.mp hf (fun k => x k - y k) ?_ i
  funext c
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    sub_mul,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun hxy c)

theorem residue1653 {a : X → ℝ} {D₀ bound err : ℝ}
    {M : Matrix (Fin N) (Letters X Y) (𝓞 E)} {q : Fin N → ℕ}
    {R : Matrix (Fin N) (Fin N) (𝓞 E)} {U : Matrix (Fin N) (Extra X) (𝓞 E)}
    {T : Matrix (Fin N ⊕ Extra X) (Letters X Y ⊕ Extra X) (𝓞 E)}
    (hq : admissiblePrimes E G q) (ht : retained1594 G a D₀ bound err M q R U T)
    (H : ℝ) (h : Fin N → ℝ) (ha : StrictAnti h) (hh : ∀ i, 0 < h i ∧ h i < H) :
    ∃ (b : ∀ j, ∀ v : PPlace E (q j), Module.Basis (Fin N) (rf186 v.val) (Fin N → rf186 v.val))
      (w : ∀ j, PPlace E (q j) → Fin N → ℝ),
    (∀ j, ∀ v : PPlace E (q j), attached1653 v.val M R U H h j (b j v) (w j v)) ∧
    (∀ j, ∀ v : PPlace E (q j),
      Function.Injective (fun r : Fin N → rf186 v.val => fun c =>
        ∑ k, r k * residueMap v.val
          (appendCols ((R*M).submatrix id (Sum.inr : Tail X Y → Letters X Y)) U k c))) ∧
    (∑ j, ∑ v : PPlace E (q j),
      (∑ i ∈ univ.filter (fun i => h i < w j v i), (w j v i - h i)/2) *
        Real.log (Nat.card (rf186 v.val))) =
      (∑ j, (H - h j) * (Module.finrank ℚ E : ℝ) * Real.log (q j)) / 2 := by
  choose b w hw using list1653 hq ht H h ha hh
  refine ⟨b,w,hw,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,hf⟩ := ht
    intro j v
    exact action1653 v.val _ (hf j v).1
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : Fintype.card (PPlace E (q j)) = Module.finrank ℚ E := by
      rw [← Nat.card_eq_fintype_card]
      exact Erdos366.RunFactors.fibre_card (hq.2 j).1 (hq.2 j).2.1
    have hN (v : PPlace E (q j)) : Nat.card (rf186 v.val) = q j := by
      rw [local_size,((hq.2 j).2.1 v.val v.property).2,pow_one,v.property]
    have hs (v : PPlace E (q j)) :
        (∑ i ∈ univ.filter (fun i => h i < w j v i), (w j v i - h i)/2) =
          (H - h j)/2 := (hw j v).2.2.1
    simp only [hs,hN,sum_const,card_univ,hc,nsmul_eq_mul]
    ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.action1653
#print axioms Erdos366.Skeleton.Neutral.residue1653
