import BW78Rates
namespace Erdos366.MixedGate
open Erdos366.Projection
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.RawPacket Erdos366.LeafScale Erdos366.ShadowAngles Erdos366.ShadowGate
open Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.FiniteShadow Erdos366.MomentProof
open Erdos366.BillGate
set_option maxRecDepth 7000

/-- Normalize the difference once. The bound is uniform in both
the number of packets and the length of the joint schedule. -/
theorem average {κ β α : Type} [Fintype κ] [Nonempty κ]
    {ι : κ → Type} [∀ a, Fintype (ι a)]
    {u : Ultrafilter α} {D e G : ℕ} {s C : ℝ} {t : Tree β Unit}
    (he : 0 < e) (hb : 0 < batch G) (hd : depth t ≤ D)
    (hj : Centered (radius G) (rootSector t))
    (hk : ∀ a, Fintype.card (ι a) = batch G * e) (hs : 0 ≤ s)
    (ready : Ready D e G C) {z : Asymptotic u}
    (h : |z| ≤ ∑ a, Erdos366.BaseChange.error u (ι a) t (fun _ => s)
      (cap t G) (slack G)) :
    let size := (Fintype.card κ : ℝ) * s * (batch G : ℝ) * (rootSector t).mass
    |z| ≤ Asymptotic.const u (size * (G:ℝ)^(-C)) ∧
    (0 < s → z = Asymptotic.const u (Asymptotic.st z) ∧
      |Asymptotic.st z / size| ≤ (G:ℝ)^(-C)) := by
  intro size
  have b : |z| ≤ ∑ _a : κ, Erdos366.ShadowGate.budget u t G C (fun _ => s) :=
    h.trans (Finset.sum_le_sum fun a _ =>
      uniform_error he ready hd hj (hk a) (.of_forall fun _ => hs))
  unfold Erdos366.ShadowGate.budget at b
  simp only [Asymptotic.mk_const,Finset.sum_const,Finset.card_univ,← map_nsmul,
    nsmul_eq_mul] at b
  have main : |z| ≤ Asymptotic.const u (size * (G:ℝ)^(-C)) := by
    refine b.trans_eq ?_
    congr 1
    unfold size
    ring
  refine ⟨main,fun pos => ?_⟩
  have hm : 0 < (rootSector t).mass := by
    by_contra! hle
    have h0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 4 by norm_num) hle)
      (Real.exp_pos (2*(Real.log (G:ℝ))^4)).le
    exact (not_lt_of_ge h0) (lt_of_lt_of_le zero_lt_one (root_lower hj))
  have hc : 0 < Fintype.card κ := Fintype.card_pos
  exact divide (by unfold size; positivity : 0 < size) main

end
end Erdos366.MixedGate
