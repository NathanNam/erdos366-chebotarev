import AA19Profile
import Z19Bound
import R68Rules

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
attribute [local instance] Erdos366.Columns.library_profiles
variable [Fintype β] [Fintype γ]

/-- The true height above the common floor, on the original band. -/
def depth (s : Set ℝ) (H : ℝ) := s.indicator (fun _ => H)

structure Near (s : Set ℝ) (H ε : ℝ) (f : ℝ → ℝ) : Prop where
  win : Window 0 f
  below : ∀ t, 0 < t → f t ≤ depth s H t
  near : ∀ t ∈ s, H ≤ f t + ε

theorem high_window {α : Type} (D : Finset α) (f : α → ℝ → ℝ)
    (hw : ∀ i, Window 0 (f i)) : Window 0 (high D f) := by
  induction D using Finset.induction_on with
  | empty => rw [Sep.high,dite_eq_right Finset.not_nonempty_empty]; exact Window.const 0
  | insert i D _ ih =>
    rw [Sep.high,dite_eq_left (Finset.insert_nonempty ..)]
    rcases D.eq_empty_or_nonempty with h|h
    · subst D
      simpa only [Finset.insert_empty,Finset.sup'_singleton] using hw i
    rw [Sep.high,dite_eq_left h] at ih
    rw [Finset.sup'_insert h]
    exact (hw i).sup ih

theorem high_near {α : Type} {s : Set ℝ} (D : Finset α) (f : α → ℝ → ℝ)
    (C : α → Set ℝ) {H ε : ℝ} (hH : 0 ≤ H) (hn : D.Nonempty)
    (hw : ∀ i, Window 0 (f i)) (hout : ∀ i t, t ∉ C i → f i t = 0)
    (hc : (⋃ i ∈ D, C i) = s)
    (ha : ∀ i t, t ∈ C i → f i t ≤ H ∧ H ≤ f i t + ε) :
    Near s H ε (high D f) := by
  refine ⟨high_window D f hw,?_,?_⟩
  · intro t _
    rw [Sep.high,dite_eq_left hn,Finset.sup'_apply]
    refine Finset.sup'_le hn _ fun i hi => ?_
    by_cases ht : t ∈ C i
    · have hs : t ∈ s := hc ▸ mem_iUnion₂.mpr ⟨i,hi,ht⟩
      rw [depth,indicator_of_mem hs]
      exact (ha i t ht).1
    · rw [hout i t ht]
      by_cases hs : t ∈ s <;> simp [depth,hs,hH]
  · intro t ht
    rw [← hc] at ht
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp ht
    rw [Sep.high,dite_eq_left hn,Finset.sup'_apply]
    exact (ha i t h).2.trans (add_le_add_left (Finset.le_sup' (fun j => f j t) hi) _)

theorem on_piece {u x H ε : ℝ} (hu : u ∈ base p)
    (hε : 0 ≤ ε) (h : x ≤ u*H ∧ u*H ≤ x+ε) :
    x/u ≤ H ∧ H ≤ x/u + ε := by
  have hp := zero_lt_one.trans_le hu.1
  have he := mul_le_mul_of_nonneg_right hu.1 hε
  constructor
  · rw [div_le_iff₀ hp,mul_comm]; exact h.1
  · rw [← sub_le_iff_le_add,le_div_iff₀ hp]
    nlinarith [h.2]

end
end Erdos366.Cells
