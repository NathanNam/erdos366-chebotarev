import SK1496MixedA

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


open Global366.GainLink.Packet
open scoped BigOperators

variable (r : TestIndex d ⊕ Current d ≃ Fin (Count d))
  (M : Matrix (TestIndex d) (Current d) (𝓞 E))

omit [IsGalois ℚ E] in
theorem reserveRead1496 (z : Fin (Count d) → E)
    (hz : ∀ b, z (r (.inr b)) = 0) (b : Current d) :
    read185 (allMix1496 d r M) (.inr (.inr b)) z =
      read185 M b (fun j => z (r (.inl j))) := by
  change (∑ i, z i * (allMix1496 d r M i (.inr (.inr b)) : E)) = _
  rw [← r.sum_comp (fun i => z i * (allMix1496 d r M i (.inr (.inr b)) : E)),
    Fintype.sum_sum_type]
  simp only [leftMix1496,hz,zero_mul,Finset.sum_const_zero,add_zero]
  rfl

omit [IsGalois ℚ E] in
theorem noPivotMix1496 (hl : ∀ i j, r (.inl i) < r (.inr j))
    (hm : Function.Bijective M.mulVec) (i : TestIndex d)
    (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ) :
    r (.inl i) ∉ pivots (marked185 (allMix1496 d r M)
      (fun c => a+1 ≤ marks242 d c g u)) := by
  intro h
  obtain ⟨z,hz,hne,ht⟩ := (Finset.mem_filter.mp h).2
  have hz' (j : Current d) : z (r (.inr j)) = 0 := ht _ (hl i j)
  obtain ⟨U,hU,_⟩ := rowInverse212 M hm
  apply hne
  rw [← recover212 M U hU (fun j => z (r (.inl j))) i]
  apply Finset.sum_eq_zero
  intro b _
  rw [← reserveRead1496 d r M z hz' b]
  have hno := off185 _ _ hz (.inr (.inr b)) (fun h => by
    have hv := h.1
    change a+1 ≤ 0 at hv
    omega)
  rw [hno,zero_mul]

omit [IsGalois ℚ E] in
theorem noDeductMix1496 (hl : ∀ i j, r (.inl i) < r (.inr j))
    (hm : Function.Bijective M.mulVec) (i : TestIndex d) :
    deduction d (allMix1496 d r M) (r (.inl i)) = 0 := by
  rw [deduction242]
  simp only [discount212,noPivotMix1496 d r M hl hm,ite_false,Finset.sum_const_zero]

omit [IsGalois ℚ E] in
theorem reindexGammaMix1496 (hr : StrictMono (fun i => r (.inl i)))
    (hl : ∀ i j, r (.inl i) < r (.inr j)) (s : Alphabet d → ℝ) (i : TestIndex d) :
    gamma (allMix1496 d r M) s (· < ·) (r (.inl i)) =
      gamma (mixedRows d M) s (· < ·) i := by
  unfold gamma
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  rw [leftMix1496]
  congr 3
  apply congrArg
  ext z
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨k | b,rfl⟩ := r.surjective j
    · refine ⟨k,hr.lt_iff_lt.mp hj,?_⟩
      rw [leftMix1496]
    · exact (not_lt_of_ge (hl i b).le hj).elim
  · rintro ⟨j,hj,rfl⟩
    refine ⟨r (.inl j),hr hj,?_⟩
    rw [leftMix1496]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reserveRead1496
#print axioms Erdos366.Skeleton.Neutral.noPivotMix1496
#print axioms Erdos366.Skeleton.Neutral.noDeductMix1496
#print axioms Erdos366.Skeleton.Neutral.reindexGammaMix1496
