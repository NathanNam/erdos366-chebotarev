import S14PackSplit

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles

open Erdos366.Jets Erdos366.Action Erdos366.Cyclic Erdos366.Rho
variable {E : Type} [Field E] [NumberField E] {l m : ℕ} {b : Set ℝ}
variable (Z : ScaledModel v κ)

variable {α : Type*} {X : ℝ}

variable [IsGalois ℚ E]

/-- The full aligned layer sum with repeated residues on disjoint supports. Per-slot maxima are taken at each
layer, with zero at an empty layer. The arithmetic readings are
combined before taking capacity. -/
theorem packed_slots {β : Type*} (w : PPlace E v.resPrime) (B : Frame Z (l+1) m b)
    (I : Sector) (a : Plane) (g : Fontaine.Branch v.resPrime E)
    (S : Finset ℤ) (T : ℤ → Finset β) (o : ℤ → β → ℕ) (f : ℤ → β → ℝ → ℝ)
    {J n : ℕ} (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ l+1)
    (ho : ∀ i ∈ S, ∀ j ∈ T i, o i j ≤ J)
    (hi : SimpleBand p b)
    (hc : ∀ᵐ z ∂logHaar, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (w.val.f:ℤ) ∣ j-i →
      (∀ y ∈ T i, f i y z = 0) ∨ (∀ y ∈ T j, f j y z = 0))
    (hf : ∀ i ∈ S, ∀ j ∈ T i, Window 0 (f i j))
    (hs : ∀ i ∈ S, ∀ j ∈ T i, ∀ᵐ r ∂logHaar, r ∉ b → f i j r = 0)
    (he : ∀ i ∈ S, ∀ j ∈ T i, ∀ᵐ r ∂logHaar, r ∈ b →
      r * f i j r ≤ ceiling v.resPrime (l+1) m)
    (hen : ∀ i ∈ S, ∀ j ∈ T i, ∀ᵐ r ∂logHaar, r ∈ b →
      (p:ℝ)^i * (r * f i j r) ≤ (n:ℝ) * Real.log p) :
    (stack a S fun i => stack a (T i) fun j =>
      literalJet Z I (l+1) m ((slotXi (prism v.resPrime) i g) ^ o i j) a (f i j)).cap a =
      BProbe.scale Z.U I (∑ i ∈ S, ∑ k ∈ Finset.range J,
        ∫ r, high ((T i).filter fun j => k < o i j) (f i) r ∂logHaar) := by
  rw [packed_split Z w B I a g S T o f hi hc hf hs he,map_sum]
  refine Finset.sum_congr rfl fun i hi' => ?_
  obtain ⟨u,hu,hx,hbound,henergy,hbest⟩ := shift_ceiling v.resPrime (l+1) m i hn
  refine one_slot Z B I a i g hu hx hbound henergy hJ hl (T i) (o i) (f i)
    (ho i hi') (hf i hi') (hs i hi') ?_
  intro j hj
  filter_upwards [he i hi' j hj,hen i hi' j hj] with r hr hr' using
    fun hb => hbest _ (hr hb) (hr' hb)

end
end Erdos366.Sep
