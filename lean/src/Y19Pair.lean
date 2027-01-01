import X19Saturate

namespace Erdos366.Bands
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.Columns MeasureTheory
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {n m : ℕ} {s t : Set ℝ} {x : ℝ}
    (B : Frame Z n m s) (C : Frame Z n m t) (I : Sector)
    (h : x ∈ Icc 0 (ceiling v.resPrime n m))

theorem width_union (hs : IsBand s) (ht : IsBand t) (hd : Disjoint s t) :
    width (s ∪ t) = width s + width t := by
  obtain ⟨a,ha,ha'⟩ := hs.lower
  obtain ⟨b,hb,hb'⟩ := ht.lower
  exact setIntegral_union hd ht.measurable ((logHaar_integrableOn_Ici_inv ha).mono_set ha')
    ((logHaar_integrableOn_Ici_inv hb).mono_set hb')

include B C in
theorem union_frame : Frame Z n m (s ∪ t) :=
  ⟨B.pos,B.more,B.band.union C.band⟩

theorem level_union (hs : IsBand s) (ht : IsBand t) (hx : 0 ≤ x) (r : ℝ) :
    max (level s x r) (level t x r) = level (s ∪ t) x r := by
  by_cases h₁ : r ∈ s
  · have hy := div_nonneg hx (hs.pos h₁).le
    by_cases h₂ : r ∈ t <;> simp [level,h₁,h₂,max_eq_left hy]
  · by_cases h₂ : r ∈ t
    · simp [level,h₁,h₂,max_eq_right (div_nonneg hx (ht.pos h₂).le)]
    · simp [level,h₁,h₂]

theorem block_union :
    block B I h ⊔ block C I h = block (union_frame B C) I h := by
  apply (BProbe.pull_inj _ (Eventually.of_forall (onto Z n))).mp
  rw [BProbe.pull_sup]
  apply BProbe.raw_injective
  unfold block
  rw [BProbe.raw_sup,recover,recover,recover,
    Z.win_sup (fit B h).win.toRadial (fit C h).win.toRadial]
  congr 1
  funext r
  exact level_union B.band C.band h.1 _

theorem block_disjoint (hd : Disjoint s t) :
    block B I h ⊓ block C I h = ⊥ := by
  apply BProbe.cap_eq_zero.mp
  have hh := BProbe.cap_modular (block B I h) (block C I h)
  rw [block_union,block_cap,block_cap,block_cap,width_union B.band C.band hd] at hh
  rw [mul_add,mul_add] at hh
  linarith

end
end Erdos366.Bands
