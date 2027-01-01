import SK1489End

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


open scoped BigOperators
open Finset Erdos366.Register
set_option maxHeartbeats 4200000
set_option maxRecDepth 31000
variable {K D : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Fintype D] (g : D → Gal(K/ℚ))


variable {I : Type} [Fintype I] (e : I ↪ D) (J : D → ℝ × ℝ)

theorem shrink1490 (h : ∀ j, j ∉ Set.range e → (J j).1 = (J j).2)
    (f : D → ℝ) (hz : ∀ j, (J j).1 = (J j).2 → f j = 0) :
    (∑ j, f j) = ∑ i, f (e i) := by
  have hs : (∑ j ∈ univ.map e, f j) = (∑ j, f j) := sum_subset (subset_univ _) (by
    intro j _ hn
    exact hz j (h j (by rintro ⟨i,rfl⟩; exact hn (mem_map.mpr ⟨i,mem_univ _,rfl⟩))))
  rw [← hs,sum_map]

omit [Fintype D] in
theorem zero1490 (φ : K →+* ℂ) (i j : D)
    (h : (J i).1 = (J i).2 ∨ (J j).1 = (J j).2) : cross1488 g φ J i j = 0 := by
  unfold cross1488
  split
  · rfl
  split
  · rcases h with h|h <;> simp only [rawBetween,h] <;> ring
  split
  · rcases h with h|h <;> simp only [rawBetween,rev871,h] <;> ring
  rfl

theorem erase1490 (h : ∀ j, j ∉ Set.range e → (J j).1 = (J j).2) :
    width1488 J = width1488 (J ∘ e) ∧
    interaction1488 g J = interaction1488 (g ∘ e) (J ∘ e) := by
  constructor
  · exact shrink1490 e J h (fun j => (J j).2 - (J j).1) (fun j he => by rw [he,sub_self])
  unfold interaction1488
  refine expect_congr rfl fun φ _ => ?_
  have hs := shrink1490 e J h (fun i => rawOne (J i)) (by
    intro j he
    simp only [rawOne,he]
    ring)
  have ht := shrink1490 e J h (fun i => ∑ j, cross1488 g φ J i j) (by
    intro i hi
    exact sum_eq_zero fun j _ => zero1490 g J φ i j (.inl hi))
  have hu (i : I) := shrink1490 e J h (cross1488 g φ J (e i))
    (fun j hj => zero1490 g J φ (e i) j (.inr hj))
  rw [hs,ht]
  simp only [hu]
  simp only [cross1488,e.injective.eq_iff,Function.comp_apply]

theorem fee1490 (h : ∀ j, j ∉ Set.range e → (J j).1 = (J j).2) (Y : ℝ) :
    main1489 g J (Fintype.card I) Y =
      main1489 (g ∘ e) (J ∘ e) (Fintype.card I) Y := by
  obtain ⟨hw,ha⟩ := erase1490 g e J h
  unfold main1489
  rw [hw,ha]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shrink1490
#print axioms Erdos366.Skeleton.Neutral.zero1490
#print axioms Erdos366.Skeleton.Neutral.erase1490
#print axioms Erdos366.Skeleton.Neutral.fee1490
