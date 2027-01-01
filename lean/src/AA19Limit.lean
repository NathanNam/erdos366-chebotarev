import AA19Fit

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

variable {ι : Type} (u : Ultrafilter ι) (I : Sector)

theorem close_le (x y : Asymptotic u) (K : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → x - y ≤ BProbe.scale u I (ε * K)) : x ≤ y := by
  apply Asymptotic.le_of_forall_le_add_const
  intro η hη
  rw [add_comm,← sub_le_iff_le_add]
  let c := |I.mass*K| + 1
  have hc : 0 < c := by unfold c; positivity
  refine (h (η/c) (div_pos hη hc)).trans ?_
  rw [BProbe.scale_apply,Asymptotic.const_le]
  have hh : I.mass*K ≤ c := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  calc
    _ = η/c * (I.mass*K) := by ring
    _ ≤ η/c * c := mul_le_mul_of_nonneg_left hh (div_pos hη hc).le
    _ = η := div_mul_cancel₀ η hc.ne'

theorem sandwich (x : Asymptotic u) (y K J Q : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ z : ℝ, x - BProbe.scale u I z ≤ BProbe.scale u I (ε * K) ∧
      BProbe.scale u I z - x ≤ BProbe.scale u I (ε * J) ∧ |z-y| ≤ 2*ε*Q) :
    x = BProbe.scale u I y := by
  apply le_antisymm
  · apply close_le u I _ _ (K+2*Q)
    intro ε hε
    obtain ⟨z,hz,_,he⟩ := h ε hε
    have ht := (BProbe.scale_le u I).mpr (abs_le.mp he).2
    rw [map_sub] at ht
    have hb := add_le_add hz ht
    rw [sub_add_sub_cancel,← map_add] at hb
    exact hb.trans_eq (congrArg _ (by ring))
  · apply close_le u I _ _ (J+2*Q)
    intro ε hε
    obtain ⟨z,_,hz,he⟩ := h ε hε
    have ht := (BProbe.scale_le u I).mpr (abs_le.mp (abs_sub_comm z y ▸ he : |y-z| ≤ 2*ε*Q)).2
    rw [map_sub] at ht
    have hb := add_le_add ht hz
    rw [sub_add_sub_cancel,← map_add] at hb
    exact hb.trans_eq (congrArg _ (by ring))

end
end Erdos366.Cells
