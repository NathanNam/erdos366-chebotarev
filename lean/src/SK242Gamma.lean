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

/-- A contraction need only send the generators into the target span. -/
theorem spanDist242 (p : EuclideanSpace ℂ C →ₗ[ℂ] EuclideanSpace ℂ Y)
    (hp : ∀ v, ‖p v‖ ≤ ‖v‖) {v : EuclideanSpace ℂ C} {w : EuclideanSpace ℂ Y}
    {A : Set (EuclideanSpace ℂ C)} {B : Set (EuclideanSpace ℂ Y)}
    (he : p v = w) (h : ∀ z ∈ A, p z ∈ Submodule.span ℂ B) :
    Metric.infDist w (Submodule.span ℂ B : Set (EuclideanSpace ℂ Y)) ≤
      Metric.infDist v (Submodule.span ℂ A : Set (EuclideanSpace ℂ C)) := by
  have hl : Submodule.span ℂ A ≤ (Submodule.span ℂ B).comap p :=
    Submodule.span_le.mpr fun z hz => h z hz
  refine (Metric.le_infDist ⟨0, (Submodule.span ℂ A).zero_mem⟩).mpr ?_
  intro z hz
  have hz' : p z ∈ (Submodule.span ℂ B : Set (EuclideanSpace ℂ Y)) := hl hz
  refine (Metric.infDist_le_dist_of_mem hz').trans ?_
  rw [← he, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact hp _

variable (e : C ⊕ D ≃ Y)

/-- Extend by zero on the new coordinates. -/
def extend242 : EuclideanSpace ℂ C →ₗ[ℂ] EuclideanSpace ℂ Y where
  toFun v := WithLp.toLp 2 (fun y => Sum.elim (fun c => v c) (fun _ => 0) (e.symm y))
  map_add' v w := by
    apply PiLp.ext
    intro y
    obtain ⟨c | b, rfl⟩ := e.surjective y <;> simp
  map_smul' a v := by
    apply PiLp.ext
    intro y
    obtain ⟨c | b, rfl⟩ := e.surjective y <;> simp

/-- Restrict to the original coordinates, including when their rows
are interleaved with the new rows. -/
def dropRows242 : EuclideanSpace ℂ Y →ₗ[ℂ] EuclideanSpace ℂ C where
  toFun v := WithLp.toLp 2 (fun c => v (e (.inl c)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem extendNorm242 (v : EuclideanSpace ℂ C) : ‖extend242 e v‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    ← e.sum_comp (fun y => ‖extend242 e v y‖ ^ 2), Fintype.sum_sum_type]
  simp [extend242]

theorem projectNorm242 (w : EuclideanSpace ℂ Y) : ‖dropRows242 e w‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    ← e.sum_comp (fun y => ‖w y‖ ^ 2), Fintype.sum_sum_type]
  apply Real.sqrt_le_sqrt
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

variable (r : Fin (Fintype.card C) ⊕ D ≃ Fin (Fintype.card Y))
  (M : Matrix (Fin (Fintype.card C)) C (𝓞 E))

omit [IsGalois ℚ E] in
/-- Padding and reindexing preserve the log distance to preceding
rows, as long as the original order is respected on the left summand.
No relative order condition is needed on the added rows. -/
theorem gamma242 (hr : StrictMono (fun i => r (.inl i))) (s : Y → ℝ)
    (i : Fin (Fintype.card C)) :
    gamma ((pad232 e M).submatrix r.symm id) s (· < ·) (r (.inl i)) =
      gamma M (fun c => s (e (.inl c))) (· < ·) i := by
  unfold gamma
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  apply congrArg Real.log
  let a : Fin (Fintype.card C) → EuclideanSpace ℂ C := fun j =>
    WithLp.toLp 2 (fun c => σ (M j c : E) * (s (e (.inl c)) : ℂ))
  let b : Fin (Fintype.card Y) → EuclideanSpace ℂ Y := fun j =>
    WithLp.toLp 2 (fun y => σ (pad232 e M (r.symm j) y : E) * (s y : ℂ))
  have upRow (j : Fin (Fintype.card C)) : extend242 e (a j) = b (r (.inl j)) := by
    apply PiLp.ext
    intro y
    obtain ⟨c | k,rfl⟩ := e.surjective y <;> simp [extend242, a, b, padLeft232]
  have downRow (j : Fin (Fintype.card C)) : dropRows242 e (b (r (.inl j))) = a j := by
    apply PiLp.ext
    intro c
    change b (r (.inl j)) (e (.inl c)) = a j c
    simp [a, b, padLeft232]
  have newRow (k : D) : dropRows242 e (b (r (.inr k))) = 0 := by
    apply PiLp.ext
    intro c
    change b (r (.inr k)) (e (.inl c)) = 0
    simp [b, padRight232]
  apply le_antisymm
  · refine spanDist242 (extend242 e) (extendNorm242 e) (upRow i) ?_
    rintro _ ⟨j,hj,rfl⟩
    exact Submodule.subset_span ⟨r (.inl j),hr hj,upRow j⟩
  · refine spanDist242 (dropRows242 e) (projectNorm242 e) (downRow i) ?_
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨k | k, rfl⟩ := r.surjective j
    · exact Submodule.subset_span ⟨k,hr.lt_iff_lt.mp hj,downRow k⟩
    · exact (newRow k).symm ▸ (Submodule.span ℂ _).zero_mem

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.spanDist242
#print axioms Erdos366.Skeleton.Neutral.extend242
#print axioms Erdos366.Skeleton.Neutral.dropRows242
#print axioms Erdos366.Skeleton.Neutral.extendNorm242
#print axioms Erdos366.Skeleton.Neutral.projectNorm242
#print axioms Erdos366.Skeleton.Neutral.gamma242
