import SK175Selected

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

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

open Finset Module
variable {K : Type} [Field K] {N : ℕ}

variable (V : Submodule K (Fin N → K)) (H : ℝ) (h : Fin N → ℝ)

theorem step179 {t : ℝ} (ht : t ≤ H) :
    forward V H h t = V ⊔ Submodule.span K {v | ∃ i, v = row K i ∧ t ≤ h i} := by
  unfold forward
  rw [show {v : Fin N → K | v ∈ V ∧ t ≤ H} = (V : Set (Fin N → K)) by ext; simp [ht],
    Submodule.span_union, Submodule.span_eq]

theorem forwardPivots179 (ha : StrictAnti h) {t : ℝ} (ht : t ≤ H) :
    pivots (forward V H h t) =
      univ.filter (fun i => t ≤ if i ∈ pivots V then H else h i) := by
  rw [step179 V H h ht]
  let S := {v : Fin N → K | ∃ i, v = row K i ∧ t ≤ h i}
  ext i
  rw [Finset.mem_filter, and_iff_right (mem_univ _)]
  by_cases hi : i ∈ pivots V
  · simp only [hi, ite_true, iff_true_intro ht, iff_true]
    obtain ⟨v,hv,hn,hz⟩ := (Finset.mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,v,Submodule.mem_sup_left hv,hn,hz⟩
  simp only [hi, ite_false]
  constructor
  · rintro hit
    obtain ⟨v,hv,hn,hz⟩ := (mem_filter.mp hit).2
    obtain ⟨a,ha₀,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
    by_contra ht'
    have hvan (k : Fin N) (hik : i ≤ k) : b k = 0 := by
      clear hv hn hz
      induction hb using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j,rfl,hj⟩ := hz
        have hne : j ≠ k := by
          rintro rfl
          exact ht' (hj.trans (ha.antitone hik))
        simp [row, hne]
      | zero => rfl
      | add f g _ _ hf hg => simp [hf,hg]
      | smul s f _ hf => simp [hf]
    apply hi
    refine mem_filter.mpr ⟨mem_univ _,a,ha₀,?_,?_⟩
    · simpa only [Pi.add_apply, hvan i le_rfl, add_zero] using hn
    · intro k hk
      simpa only [Pi.add_apply,hvan k hk.le,add_zero] using hz k hk
  · intro ht'
    have hm : row K i ∈ Submodule.span K S :=
      Submodule.subset_span (show row K i ∈ S from ⟨i,rfl,ht'⟩)
    exact mem_filter.mpr ⟨mem_univ _,row K i,Submodule.mem_sup_right hm,
      by simp [row],fun k hk => by simp [row,hk.ne]⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.step179
#print axioms Erdos366.Skeleton.Neutral.forwardPivots179
