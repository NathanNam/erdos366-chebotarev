import A64Ann

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone Erdos366.Columns
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R]
variable (C : Coeff u R X)

theorem kill_pair (a b : R) (P : BProbe L I X)
    (ha : a ∈ ann C P) : Ideal.span ({a,b} : Set R) ≤ ann C (C.ker b P) := by
  rw [Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
  exact ⟨reverse_ann C (C.ker_le b P) ha, C.kill_ker b P⟩

/-- A dual scalar detects every missing annihilator. -/
theorem recover_pair (a b η : R) (P : BProbe L I X) (hp : P.Stable)
    (ha : a ∈ ann C P)
    (h : ∀ t : R, η*t ∈ ann C P ↔ t ∈ Ideal.span ({a,b} : Set R)) :
    ann C (C.ker b P) = Ideal.span ({a,b} : Set R) := by
  have hb := (h b).mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  rw [mem_ann,C.star_mul] at hb
  have hl : C.star η P ≤ C.ker b P := C.le_ker.mpr ⟨C.star_le hp _,hb⟩
  refine le_antisymm (fun t ht => (h t).mp ?_) (kill_pair C a b P ha)
  rw [mem_ann,C.star_mul]
  exact reverse_ann C hl ht

theorem ker_test (a : R) (P Q : BProbe L I X) :
    Q ≤ C.ker a P ↔ Q ≤ P ∧ a ∈ ann C Q := C.le_ker

end
end Erdos366.Action
