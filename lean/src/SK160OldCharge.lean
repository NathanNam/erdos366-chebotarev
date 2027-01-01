import SK160OldBounds
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


/-- A plan-independent constant for the old-marker estimate. -/
def oldRate (K : Type) [Field K] [NumberField K] (C : ℝ) : ℝ :=
  2 * Real.exp 1 * ((Fintype.card (K →+* ℂ) : ℝ) * (C + 1 + oldPsiBound C) /
    Module.finrank ℚ K)

/-- One old marker is exponentially small compared with the output
mass, even with the full height allowance. -/
theorem oldCharge_le (p : Plan d G) {C : ℝ} (hC : 0 < C) (hG : 1 ≤ (G:ℝ))
    (ht : heights d p C) (a : Fin p.A) (c : Current d) (b : Fin (batch G))
    (z : L × Gal(E/ℚ) × Band)
    (hlo : p.κ₀ * Real.exp G < share d z.1 * z.2.2.lo)
    (hsize : 1/C ≤ logSize z.2.2)
    (hm : (p.tag z.1).mass ≤ 2 * p.out.mass) :
    oldCharge d p a c b z ≤
      p.out.mass * oldRate E C * ((G:ℝ)^100 * Real.exp (-(G:ℝ))) := by
  let J := expanded d z.1 z.2.2 1 one_pos G
  let H := C * (G:ℝ)^100
  let V := C + 1 + oldPsiBound C
  let t := p.pkt a (onX d c)
  let f (φ : E →+* ℂ) (w : Assign d p (onX d)) :=
    φ (z.2.1 (t.leaf z.1 b (w (a,c)) : E))
  let price (φ : E →+* ℂ) :=
    Real.log (Real.sqrt (1 + (∑ w, ‖f φ w‖^2) / Fintype.card (Assign d p (onX d)))) +
      modePsi (J.hi / J.lo)
  obtain ⟨hl,hψ⟩ := oldBandBounds d p hC z.1 z.2.2 hlo hsize
  have hψ₀ : 0 ≤ oldPsiBound C := by unfold oldPsiBound; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  have hprice (φ : E →+* ℂ) : price φ ≤ V * (G:ℝ)^100 := by
    have hf (w : Assign d p (onX d)) : ‖f φ w‖ ≤ Real.exp H :=
      (ht a (onX d c) (w (a,c)) b (φ.toRatAlgHom.comp z.2.1.toAlgHom)).2 z.1
    have hps : price φ ≤ H + 1 + oldPsiBound C :=
      add_le_add (oldSquareLog (f φ) (by unfold H; positivity) hf) hψ
    refine hps.trans ?_
    unfold H V
    have hg : 1 ≤ (G:ℝ)^100 := one_le_pow₀ hG
    linarith only [hg,mul_le_mul_of_nonneg_left hg hψ₀]
  have hr : (∑ φ, price φ) / Module.finrank ℚ E ≤
      Fintype.card (E →+* ℂ) * (V * (G:ℝ)^100) / Module.finrank ℚ E := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (sum_le_sum (s := univ) (fun i _ => hprice i)).trans_eq (by simp)
  have hj : 0 ≤ 1 / J.lo - 1 / J.hi :=
    sub_nonneg.mpr (one_div_le_one_div_of_le J.pos J.lt.le)
  have htag := (p.tag z.1).mass_pos
  have hκ := p.pos
  have hleft : p.κ₀ * (p.tag z.1).mass * (1/J.lo-1/J.hi) ≤
      (Real.exp 1 * Real.exp (-(G:ℝ))) * (2 * p.out.mass) := by
    rw [mul_right_comm]
    exact mul_le_mul hl hm htag.le (by positivity)
  change p.κ₀ * (p.tag z.1).mass * (1/J.lo-1/J.hi) *
    ((∑ φ, price φ) / Module.finrank ℚ E) ≤ _
  apply (mul_le_mul_of_nonneg_left hr (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right hleft (by positivity)).trans
  unfold V oldRate
  exact le_of_eq (by ring)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldRate
#print axioms Erdos366.Skeleton.Neutral.oldCharge_le
