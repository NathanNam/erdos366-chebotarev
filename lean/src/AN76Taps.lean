import AN76Entropy

namespace Erdos366.Carry
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor

variable {X Y : Type} [Fintype X] [Nonempty X] (f : X → Y)

theorem shannon_code (s : Finset Y) (hs : (s : Set Y) ⊆ Set.range f) :
    ∑ y ∈ s, Real.exp (-(-Real.log (mass f y))) ≤ 1 := by
  have hi : s ⊆ univ.image f := by
    intro y hy
    obtain ⟨x,rfl⟩ := hs hy
    exact mem_image_of_mem f (mem_univ x)
  calc
    _ = ∑ y ∈ s, mass f y := by
      apply sum_congr rfl
      intro y hy
      rw [neg_neg,Real.exp_log (mass_pos f y (hi hy))]
    _ ≤ ∑ y ∈ univ.image f, mass f y :=
      sum_le_sum_of_subset_of_nonneg hi (fun y _ _ => mass_nonneg f y)
    _ = 1 := total f

omit [Nonempty X] in
theorem shannon_length :
    (∑' x, -Real.log (mass f (f x))) / (Nat.card X : ℝ) = entropy f := by
  rw [tsum_fintype,Nat.card_eq_fintype_card]
  change mean (fun x => -Real.log (mass f (f x))) = _
  rw [expectation f (fun y => -Real.log (mass f y))]
  unfold entropy
  simp only [neg_mul,mul_neg]

/-- The two inequalities of Prices 3.17 in the supplied finite cone model.
The entropy is for all assignments, including those of any earlier extension. -/
theorem entropy_taps {L : PriceModel} {I : Sector} {A : Env X} {b : Body L X}
    {S : Finset Plane} (hb : b.Sep) (ht : A.Typed I f) (hs : S.Nonempty)
    (hh : b + Body.taps L S f ≤ b) (T : Finset Plane) :
    0 ≤ (b + Body.taps L T f).cost A - b.cost A ∧
    (b + Body.taps L T f).cost A - b.cost A ≤ (I.w (S ∪ T) - I.w S) * entropy f := by
  have h := Proof.cost_taps_le hb ht hs hh T (fun y => -Real.log (mass f y)) (shannon_code f)
  rw [shannon_length] at h
  exact ⟨sub_nonneg.mpr (Proof.cost_mono A hb (hb.add_right _) (b.le_add _)),
    sub_le_iff_le_add'.mpr h⟩

end
end Erdos366.Carry
