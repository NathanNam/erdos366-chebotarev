import SK186RankFill

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8400

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open Finset Module
open scoped Pointwise

variable (v : FinPlace E) (R : Matrix (Fin N) (Fin N) (𝓞 E))

/-- Ignore the diagonal at the distinguished label. The remaining
columns are independent by looking at the first nonzero coefficient
of a putative relation. -/
theorem triRank186 (j : Fin N)
    (ht : ∀ i j, i < j → R i j = 0)
    (hd : ∀ i, i ≠ j → residueMap v (R i i) ≠ 0) :
    N ≤ finrank (rf186 v) (colSpace186 v R) + 1 := by
  let s := univ.erase j
  let b (i : ↥s) (k : Fin N) := residueMap v (R k i.val)
  have hi : LinearIndependent (rf186 v) b := by
    apply Fintype.linearIndependent_iff.mpr
    intro c he i
    by_contra h
    let u := univ.filter fun l => c l ≠ 0
    have hu : u.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    obtain ⟨k,hk,hmin⟩ := u.exists_min_image Subtype.val hu
    have hh := congrFun he k.val
    simp only [b,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
    rw [sum_eq_single_of_mem k (mem_univ k)] at hh
    · exact mul_ne_zero (mem_filter.mp hk).2 (hd k.val (mem_erase.mp k.property).1) hh
    · intro l _ hl
      by_cases h₀ : c l = 0
      · rw [h₀,zero_mul]
      have hlt : k.val < l.val := lt_of_le_of_ne
        (hmin l (mem_filter.mpr ⟨mem_univ _,h₀⟩)) (fun e => hl (Subtype.ext e.symm))
      rw [ht _ _ hlt,map_zero,mul_zero]
  have hs : Submodule.span (rf186 v) (Set.range b) ≤ colSpace186 v R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact colMem186 v R i.val
  have hle := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hi,Fintype.card_coe,show s = univ.erase j from rfl,
    card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin] at hle
  exact Nat.sub_le_iff_le_add.mp hle

/-- Surjectivity over the integers suffices to write each old column
as a combination of the new ones before reduction. -/
theorem transform186 (M : Matrix (Fin N) A (𝓞 E))
    (hm : Function.Surjective M.mulVec) :
    colSpace186 v R ≤ colSpace186 v (R * M) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨x,hx⟩ := hm (Pi.single j 1)
  have he := congrArg R.mulVec hx
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_single_one] at he
  have hs : (fun i => residueMap v (R i j)) =
      ∑ a, residueMap v (x a) • (fun i => residueMap v ((R*M) i a)) := by
    funext i
    have hi := congrArg (residueMap v) (congrFun he i)
    simpa only [Matrix.mulVec,dotProduct,Matrix.col_apply,map_sum,map_mul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm] using hi.symm
  change (fun i => residueMap v (R i j)) ∈ colSpace186 v (R*M)
  rw [hs]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (colMem186 v (R*M) i)

variable {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix (Fin N) (Letters X Y) (𝓞 E))

/-- After deleting X, restoring its columns would span with the first
auxiliary column. Thus only card X further columns are required. -/
theorem tailRank186 (hm : Function.Surjective M.mulVec)
    (x : Fin N → ℕ)
    (h : colSpace186 v R ⊔ (rf186 v) ∙ grid186 v x = ⊤) :
    N ≤ finrank (rf186 v)
      (colSpace186 v (R * (M.submatrix id (Sum.inr : Tail X Y → Letters X Y))) ⊔
        (rf186 v) ∙ grid186 v x : Submodule (rf186 v) (Fin N → rf186 v)) +
      Fintype.card X := by
  let V := colSpace186 v (R * (M.submatrix id (Sum.inr : Tail X Y → Letters X Y)))
  let W := (rf186 v) ∙ grid186 v x
  let old (a : X) (i : Fin N) := residueMap v ((R*M) i (.inl a))
  refine deficit186 (V ⊔ W) old (eq_top_iff.mpr ?_)
  rw [← h]
  refine sup_le ((transform186 v R M hm).trans ?_) (le_sup_right.trans le_sup_left)
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  rcases a with a | a
  · exact (le_sup_right : Submodule.span (rf186 v) (Set.range old) ≤
      (V ⊔ W) ⊔ Submodule.span (rf186 v) (Set.range old)) (Submodule.subset_span ⟨a,rfl⟩)
  · have he : (fun i => residueMap v ((R*M) i (.inr a))) ∈ V := by
      exact colMem186 v (R * (M.submatrix id (Sum.inr : Tail X Y → Letters X Y))) a
    exact (le_sup_left.trans le_sup_left : V ≤
      (V ⊔ W) ⊔ Submodule.span (rf186 v) (Set.range old)) he

/-- Distinct rational primes on the diagonal leave all but one pivot
nonzero above each member of the list. -/
theorem atSite186 (q : Fin N → ℕ) (hq : Function.Injective q) (hp : ∀ i, (q i).Prime)
    (j : Fin N) (hv : v.resPrime.val = q j)
    (ht : ∀ i j, i < j → R i j = 0)
    (hd : ∀ i, R i i = (q i : 𝓞 E)) :
    N ≤ finrank (rf186 v) (colSpace186 v R) + 1 := by
  apply triRank186 v R j ht
  intro i hi
  rw [hd,map_natCast,Ne,zeroChar186,hv]
  intro h
  exact hi (hq ((Nat.prime_dvd_prime_iff_eq (hp j) (hp i)).mp h).symm)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.triRank186
#print axioms Erdos366.Skeleton.Neutral.transform186
#print axioms Erdos366.Skeleton.Neutral.tailRank186
#print axioms Erdos366.Skeleton.Neutral.atSite186
