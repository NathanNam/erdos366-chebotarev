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

omit [Fintype β] in
theorem Ready.mono {A : Family p β} {q : β → ℕ} {X : ℝ} {L d k : ℕ}
    (hd : Ready A q X L d) (h : d ≤ k) : Ready A q X L k := by
  obtain ⟨hd,hX,J,n,hJ,hn,hl,hk,hq,hs⟩ := hd
  have hu := pow_le_pow_right₀ (Read366.pgt p).le (Nat.sub_le_sub_right h L)
  exact ⟨hd.trans_le h,hX.trans (mul_le_mul_of_nonneg_right hu
      (Real.log_pos (Read366.pgt p)).le),J,n,hJ,hn,hl,hk.trans hu,hq,fun γ i z =>
    ⟨(hs γ i z).1.trans_le (add_le_add_left (by exact_mod_cast h) _),(hs γ i z).2⟩⟩

/-- The threshold depends on the bands, orders and depth. The choice of
root may be increased after the precision has been set. -/
theorem thresholds (A : Family p β) (q : β → ℕ) (H : ℝ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L ≥ L₀, ∃ d₀ : ℕ, L < d₀ ∧ ∀ d ≥ d₀,
      ∃ R : ℝ, (p.val:ℝ) ≤ R ∧ support A ⊆ Iic R ∧ Ready A q (R*H) L d := by
  obtain ⟨R,hr,hb⟩ := support_bound A
  obtain ⟨L₀,h⟩ := eventual_precision A q (R*H)
  refine ⟨L₀+1,Nat.succ_pos _,fun L hL => ?_⟩
  obtain ⟨d₀,hd⟩ := h L (by omega)
  exact ⟨d₀,hd.1,fun _ h' => ⟨R,hr,hb,hd.mono h'⟩⟩

end
end Erdos366.Cells
