import SK232End
import SK212End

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


variable {C D Y : Type} [Fintype C] [Fintype D] [Fintype Y]
  (e : C ⊕ D ≃ Y) (r : Fin (Fintype.card C) ⊕ D ≃ Fin (Fintype.card Y))
  (M : Matrix (Fin (Fintype.card C)) C (𝓞 E))
omit [IsGalois ℚ E] [NumberField E]

theorem readLeft242 (z : Fin (Fintype.card Y) → E) (c : C) :
    read185 ((pad232 e M).submatrix r.symm id) (e (.inl c)) z =
      read185 M c (fun i => z (r (.inl i))) := by
  change (∑ j, z j * (pad232 e M (r.symm j) (e (.inl c)) : E)) =
    ∑ i, z (r (.inl i)) * (M i c : E)
  rw [← r.sum_comp (fun j => z j * (pad232 e M (r.symm j) (e (.inl c)) : E)),
    Fintype.sum_sum_type]
  simp [padLeft232,padRight232]

theorem readRight242 (z : Fin (Fintype.card Y) → E) (b : D) :
    read185 ((pad232 e M).submatrix r.symm id) (e (.inr b)) z = z (r (.inr b)) := by
  change (∑ j, z j * (pad232 e M (r.symm j) (e (.inr b)) : E)) = _
  rw [← r.sum_comp (fun j => z j * (pad232 e M (r.symm j) (e (.inr b)) : E)),
    Fintype.sum_sum_type]
  simp [padLeft232,padRight232,Matrix.one_apply]

/-- A marked omitted generator restricts to zero since the retained
matrix has a right inverse. A marked retained generator restricts
to the generator at the corresponding retained column. -/
theorem project242 (hm : Function.Bijective M.mulVec) (mark : Y → Prop)
    {z : Fin (Fintype.card Y) → E}
    (hz : z ∈ marked185 ((pad232 e M).submatrix r.symm id) mark) :
    (fun i => z (r (.inl i))) ∈ marked185 M (fun c => mark (e (.inl c))) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha,h⟩ := hz
    obtain ⟨c|b,rfl⟩ := e.surjective a
    · refine Submodule.subset_span ⟨c,ha,fun c' => ?_⟩
      rw [← readLeft242 e r M z c',h]
      simp
    obtain ⟨U,hU,_⟩ := rowInverse212 M hm
    have H : (fun i => z (r (.inl i))) = 0 := by
      funext i
      rw [← recover212 M U hU (fun j => z (r (.inl j))) i]
      apply Finset.sum_eq_zero
      intro a _
      rw [← readLeft242 e r M z a,h]
      simp
    rw [H]
    exact Submodule.zero_mem _
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

/-- Extension by zero carries every retained generator to a generator
in the padded presentation for arbitrary marks on the other columns. -/
theorem inject242 (mark : Y → Prop) {z : Fin (Fintype.card C) → E}
    (hz : z ∈ marked185 M (fun c => mark (e (.inl c)))) :
    (fun j => Sum.elim z (fun _ => 0) (r.symm j)) ∈
      marked185 ((pad232 e M).submatrix r.symm id) mark := by
  let f : (Fin (Fintype.card C) → E) →ₗ[E] (Fin (Fintype.card Y) → E) :=
    { toFun := fun u j => Sum.elim u (fun _ => 0) (r.symm j)
      map_add' := by
        intro u v
        funext j
        obtain ⟨i|b,rfl⟩ := r.surjective j <;> simp
      map_smul' := by
        intro a u
        funext j
        obtain ⟨i|b,rfl⟩ := r.surjective j <;> simp }
  change f z ∈ _
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha,h⟩ := hz
    refine Submodule.subset_span ⟨e (.inl a),ha,fun y => ?_⟩
    obtain ⟨c|b,rfl⟩ := e.surjective y
    · rw [readLeft242]
      simp [f,h]
    rw [readRight242]
    simp [f]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- The retained last pivots are exactly the old last pivots. The other
rows may be interleaved arbitrarily, even when they carry active marks. -/
theorem pivot242 (hr : StrictMono (fun i => r (.inl i)))
    (hm : Function.Bijective M.mulVec) (mark : Y → Prop) (i : Fin (Fintype.card C)) :
    r (.inl i) ∈ pivots (marked185 ((pad232 e M).submatrix r.symm id) mark) ↔
      i ∈ pivots (marked185 M (fun c => mark (e (.inl c)))) := by
  simp only [pivots,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨z,hz,hi,h⟩
    exact ⟨_,project242 e r M hm mark hz,hi,fun j hj => h _ (hr hj)⟩
  rintro ⟨z,hz,hi,h⟩
  refine ⟨_,inject242 e r M mark hz,by simpa using hi,fun j hj => ?_⟩
  obtain ⟨k|b,rfl⟩ := r.surjective j
  · simpa using h k (hr.lt_iff_lt.mp hj)
  simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.readLeft242
#print axioms Erdos366.Skeleton.Neutral.readRight242
#print axioms Erdos366.Skeleton.Neutral.project242
#print axioms Erdos366.Skeleton.Neutral.inject242
#print axioms Erdos366.Skeleton.Neutral.pivot242
