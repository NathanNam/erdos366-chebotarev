import BF79Layout
import OAI.NumberTheory.Beal.Segre.Read

namespace Erdos366.FreshGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {g : Angle} {J : Sector} {h d : ℝ}

def bill (T : Series u) (g : Angle) (n : ℕ) (F : Type) [Field F] [Finite F]
    (J : Sector) (h : ℝ) : Asymptotic u :=
  (Segre.outputs g n (Probe.mask J 0 (up h) : Probe T g.all (fun _ => F))).cost

theorem upper (T : Series u) (j : J ≤ g.all) (n : ℕ) (F : Type) [Field F] [Finite F]
    (hh : 0 ≤ h) :
    bill T g n F J h ≤ Asymptotic.const u (h * J.mass * Real.log (Nat.card F) * (2*(n:ℝ))) := by
  let P : Probe T g.all (fun _ => F) := Probe.mask J 0 (up h)
  have ub : (Segre.outputs g n P).UB
      (Finset.univ.sup (fun _ : Fin (2*n-1) => ⊥))
      (∑ _ : Fin (2*n-1), P.defect (Probe.tap 0)) :=
    Read.ub_finset_sup (d := (Finset.univ : Finset (Fin (2*n-1))))
      fun k _ => Probe.read_ub_bot (Segre.typed_output k) P
  have hc := ub.cost
  have le : Probe.tap 0 ≤ P := Probe.tap_le_mask j (by intro r _; simpa using hh)
  rw [Finset.sup_bot, Read.cost_bot,zero_add, Probe.defect_tap_right le] at hc
  unfold P Probe.mask at hc
  rw [Probe.cap_focus _ _ j, Probe.cap_zero, Probe.len_tap, Asymptotic.mk_const, Sector.dot_up,
    ← map_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  apply hc.trans
  rw [Asymptotic.const_le]
  have hq : 0 ≤ Real.log (Nat.card F) := Real.log_nonneg (by exact_mod_cast Finite.one_lt_card.le)
  have ll : ((2*n-1:ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast Nat.sub_le (2*n) 1
  have := J.mass_pos
  apply le_trans (mul_le_mul_of_nonneg_right ll (by positivity))
  exact le_of_eq (by ring)

theorem lower (ht : Segre.Saturated T) (k : g.mid ≤ J) (j : J ≤ g.all) (n : ℕ)
    (F : Type) [Field F] [Finite F] (hh : 0 ≤ h) :
    Asymptotic.const u (h * g.ω * Real.log (Nat.card F) *
       (2*(n:ℝ)*(1-10*g.η) - Real.sqrt (2*(n:ℝ)))) ≤ bill T g n F J h := by
  apply (ht g n F h hh).trans
  apply Read.cost_mono
  apply Segre.outputs_le
  unfold Probe.mask
  rw [← Probe.focus_focus _ _ k j]
  exact Probe.focus_mono j (Probe.mask_le_tap k (by intro r _; simpa using hh))

end
end Erdos366.FreshGate
