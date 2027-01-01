import SK179Rank
import SK185Jets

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


open Finset Module

variable {A : Type} [Fintype A] {N : ℕ}

omit [IsGalois ℚ E] [NumberField E] in
/-- A unimodular rectangular presentation also has a two-sided inverse
when the coordinate type is not definitionally the row index type. -/
theorem rowInverse212 [DecidableEq A] (M : Matrix (Fin N) A (𝓞 E))
    (hm : Function.Bijective M.mulVec) :
    ∃ U : Matrix A (Fin N) (𝓞 E), M * U = 1 ∧ U * M = 1 := by
  obtain ⟨U,hU⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hm.2
  refine ⟨U,hU,Matrix.ext_iff_mulVec.mpr fun x => hm.1 ?_⟩
  rw [Matrix.one_mulVec,Matrix.mulVec_mulVec,← Matrix.mul_assoc,hU,Matrix.one_mul]

omit [IsGalois ℚ E] [NumberField E] in
/-- Recover any row of coefficients by applying the right inverse
to its readings, after mapping integral entries to the field. -/
theorem recover212 (M : Matrix (Fin N) A (𝓞 E)) (U : Matrix A (Fin N) (𝓞 E))
    (hu : M * U = 1) (z : Fin N → E) (j : Fin N) :
    (∑ b, read185 M b z * (U b j : E)) = z j := by
  have h (i : Fin N) : (∑ b, (M i b : E) * (U b j : E)) =
      if i = j then 1 else 0 := by
    have he := congrArg (fun W : Matrix (Fin N) (Fin N) (𝓞 E) => (W i j : E)) hu
    simpa only [Matrix.mul_apply,Matrix.one_apply,RingOfIntegers.coe_eq_algebraMap,
      map_sum,map_mul,apply_ite (algebraMap (𝓞 E) E),map_one,map_zero] using he
  change (∑ b, (∑ i, z i * (M i b : E)) * (U b j : E)) = z j
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,h]
  simp

omit [IsGalois ℚ E] [NumberField E] in
/-- The marked row space is spanned freely by the rows of the inverse
indexed by marked letters. Distinct copies count separately. -/
theorem markRank212 (M : Matrix (Fin N) A (𝓞 E)) (hm : Function.Bijective M.mulVec)
    {B : Type} (s : Finset B) (e : B → A) (he : Function.Injective e)
    (mark : A → Prop) (hs : ∀ b, mark b ↔ ∃ i ∈ s, b = e i) :
    finrank E (marked185 M mark) = s.card := by
  obtain ⟨U,h₁,h₂⟩ := rowInverse212 M hm
  let f (i : ↥s) (j : Fin N) : E := U (e i.val) j
  have hf (i : ↥s) (b : A) : read185 M b (f i) = if b = e i.val then 1 else 0 := by
    have h := congrArg (fun W : Matrix A A (𝓞 E) => (W (e i.val) b : E)) h₂
    change (∑ j, (U (e i.val) j : E) * (M j b : E)) = _
    simpa only [Matrix.mul_apply,Matrix.one_apply,RingOfIntegers.coe_eq_algebraMap,
      map_sum,map_mul,apply_ite (algebraMap (𝓞 E) E),map_one,map_zero,eq_comm (a := b)] using h
  have hi : LinearIndependent E f := by
    refine Fintype.linearIndependent_iff.mpr fun c h i => ?_
    have h' := congrArg (read185 M (e i.val)) h
    rw [map_sum,map_zero,sum_eq_single_of_mem i (mem_univ _)] at h'
    · simpa only [map_smul,hf,ite_true,smul_eq_mul,mul_one] using h'
    · intro j _ hj
      rw [map_smul,hf,ite_eq_right (fun hij => hj (Subtype.ext (he hij.symm))),smul_zero]
  have hs' : marked185 M mark = Submodule.span E (Set.range f) := by
    unfold marked185
    congr 1
    ext z
    constructor
    · rintro ⟨b,hb,hz⟩
      obtain ⟨i,hi,rfl⟩ := (hs b).mp hb
      refine ⟨⟨i,hi⟩,funext fun j => ?_⟩
      rw [← recover212 M U h₁ (f ⟨i,hi⟩) j,← recover212 M U h₁ z j]
      exact sum_congr rfl fun a _ => congrArg (· * (U a j : E))
        ((hf ⟨i,hi⟩ a).trans (hz a).symm)
    · rintro ⟨i,rfl⟩
      exact ⟨e i.val,(hs _).mpr ⟨i.val,i.property,rfl⟩,hf i⟩
  rw [hs',finrank_span_eq_card hi,Fintype.card_coe]

omit [IsGalois ℚ E] in
/-- Every layer in the actual deduction, including a layer with
no active letters. Pivots are last indices in the row basis. -/
theorem pivots212 (M : Rows d) (hm : Function.Bijective M.mulVec)
    (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ) :
    (pivots (jetSubspace d M 1 g u a)).card =
      (Finset.univ.filter (fun i : ↥d.positiveMass => a ≤ counts d.marked i.val g u)).card := by
  rw [jets185,Matrix.one_mul]
  refine (orderedRank179 _ (fun j => OrderDual.toDual j) (fun _ _ h => h)).trans ?_
  refine markRank212 M hm _ (fun i => Sum.inl (Sum.inl i))
    (fun i j h => Sum.inl.inj (Sum.inl.inj h)) _ ?_
  intro b
  simp only [active185,mem_filter,mem_univ,true_and,and_comm]


omit [IsGalois ℚ E] [NumberField E] in
/-- Arbitrary marked letters, including distinct copies of a single
original symbol. -/
theorem markedCard212 {C : Type} [Fintype C]
    (M : Matrix (Fin N) C (𝓞 E)) (hm : Function.Bijective M.mulVec) (A : C → Prop) :
    (pivots (marked185 M A)).card = (Finset.univ.filter A).card := by
  refine (orderedRank179 _ (fun j => OrderDual.toDual j) (fun _ _ h => h)).trans ?_
  refine markRank212 M hm _ id Function.injective_id _ ?_
  intro b
  simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rowInverse212
#print axioms Erdos366.Skeleton.Neutral.recover212
#print axioms Erdos366.Skeleton.Neutral.markRank212
#print axioms Erdos366.Skeleton.Neutral.pivots212
#print axioms Erdos366.Skeleton.Neutral.markedCard212
