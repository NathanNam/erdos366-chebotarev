import SK1604Order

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
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 650000
set_option maxRecDepth 17000

omit [IsGalois ℚ E]

variable (e : Fin (Count d) ⊕ (Extra (Padded d)) ≃ Fin (Fintype.card (Alphabet d ⊕ (Extra (Padded d)))))
    (hl : ∀ i j, e (.inl i) < e (.inr j))
    (W : Rows d) (U : Matrix (Fin (Count d)) (Extra (Padded d)) (𝓞 E))
    (T : Matrix (Fin (Count d) ⊕ (Extra (Padded d))) (Alphabet d ⊕ (Extra (Padded d))) (𝓞 E))
    (hc : ∀ i, T (.inl (Fin.rev i)) = appendCols W U i)
    (v : FinPlace E)
    (hv : fullAt v (appendCols (W.submatrix id (Sum.inr : (Tail (Padded d) (Coord n S)) → _)) U))

include hl hc hv in
theorem noPivot1604 (i : Fin (Count d)) (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ) :
    e (.inl i) ∉ pivots (marked185 (T.submatrix e.symm id) (fun c => a+1 ≤ (Sum.elim (marks242 d) (fun _ : (Extra (Padded d)) => 0)) c g u)) := by
  intro mem
  obtain ⟨z,hz,hne,hzero⟩ := (Finset.mem_filter.mp mem).2
  have rest (j : (Extra (Padded d))) : z (e (.inr j)) = 0 := hzero _ (hl i j)
  let b := fun j : Fin (Count d) => z (e (.inl (Fin.rev j)))
  let A := appendCols (W.submatrix id (Sum.inr : (Tail (Padded d) (Coord n S)) → _)) U
  let rev : Fin (Count d) ≃ Fin (Count d) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have kernel : ∑ j, b j • (fun c => (A j c : E)) = 0 := by
    funext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have ho := markOnly185 _ _ hz (silent1604 d c) (silentMark1604 d c a g u)
    rw [← e.sum_comp,Fintype.sum_sum_type] at ho
    simp only [rest,zero_mul,Finset.sum_const_zero,add_zero,Matrix.submatrix_apply,
      Equiv.symm_apply_apply,id_eq] at ho
    rw [← rev.sum_comp] at ho
    simpa only [rev,Equiv.coe_fn_mk,hc,silentRow1604,b,A] using ho
  have van := Fintype.linearIndependent_iff.mp (full185 v A hv) b kernel (Fin.rev i)
  exact hne (by simpa only [b,Fin.rev_rev] using van)

include hl hc hv in
theorem reverseDiscount1604 (i : Fin (Count d)) :
    discount212 d.mesh (Fintype.card L) (Sum.elim (marks242 d) (fun _ : (Extra (Padded d)) => 0)) (T.submatrix e.symm id) (e (.inl i)) = 0 := by
  simp only [discount212,noPivot1604 d e hl W U T hc v hv i,ite_false,Finset.sum_const_zero]

theorem fromRetained1604 {D₀ B err : ℝ} {M : Rows d} {q : Fin (Count d) → ℕ}
    {R : Matrix (Fin (Count d)) (Fin (Count d)) (𝓞 E)} {U : Matrix (Fin (Count d)) (Extra (Padded d)) (𝓞 E)}
    {T : Matrix (Fin (Count d) ⊕ (Extra (Padded d))) (Alphabet d ⊕ (Extra (Padded d))) (𝓞 E)}
    (hq : admissiblePrimes E G q)
    (h : retained1594 G (scaledMass d) D₀ B err M q R U T) (i : Fin (Count d)) :
    discount212 d.mesh (Fintype.card L) (Sum.elim (marks242 d) (fun _ : (Extra (Padded d)) => 0)) (T.submatrix (index1604 d).symm id)
      (index1604 d (.inl i)) = 0 := by
  let : Fact (q i).Prime := ⟨(hq.2 i).1⟩
  let place : PPlace E (q i) := Classical.ofNonempty
  exact reverseDiscount1604 d (index1604 d) (apart1604 d) (R*M) U T h.2.2.2.2.2.2.1
    place.val (h.2.2.2.2.2.2.2.2 i place).1 i

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.noPivot1604
#print axioms Erdos366.Skeleton.Neutral.reverseDiscount1604
#print axioms Erdos366.Skeleton.Neutral.fromRetained1604
