import SK149Stages
import SK149Packet
import SK149Det

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet
open Global366.GainLink Global366.RealLocal MeasureTheory Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8100
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

variable (T : Family E) (Y : System E (Module.finrank ℚ E) n)
  (t : (E →ₐ[ℚ] ℂ) → P → ℝ) (st : ℕ → Stage d)

theorem rowLogLimit (hr : Realizes d T Y t st) (ht : d.positiveBound t)
    (i : ↥d.positiveMass) :
    Tendsto (fun k : ℕ => RowSystem.avgLog ((st k).a i) - (k:ℝ) - scaledMass d (.inl i))
      atTop (𝓝 ((∑ τ, Real.log (t τ i.val)) / (Module.finrank ℚ E:ℝ))) := by
  have h (τ : E →ₐ[ℚ] ℂ) :
      Tendsto (fun k : ℕ => (-(k:ℝ) - scaledMass d (.inl i)) + Real.log ‖τ ((st k).a i)‖)
        atTop (𝓝 (Real.log (t τ i.val))) := by
    apply ((hr.scale i τ).log (ht.1 τ i.val i.property).ne').congr'
    refine Eventually.of_forall fun k : ℕ => ?_
    have ha : ‖τ ((st k).a i)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr (((hr.pad k).1 i).1))
    dsimp only
    rw [Real.log_mul (Real.exp_pos _).ne' ha, Real.log_exp]
  apply ((tendsto_finsetSum univ (fun τ _ => h τ)).div_const
    (Module.finrank ℚ E:ℝ)).congr'
  refine Eventually.of_forall fun k : ℕ => ?_
  have he : (Module.finrank ℚ E:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  dsimp only
  rw [sum_add_distrib, sum_const, card_univ, AlgHom.card, nsmul_eq_mul, add_div,
      mul_div_cancel_left₀ _ he, RowSystem.avgLog]
  ring

theorem logLimit (hr : Realizes d T Y t st) (ht : d.positiveBound t) :
    Tendsto (fun k : ℕ => graphLog d (st k) + (k:ℝ) * rTotal d) atTop
      (𝓝 (d.rows.logdet + d.positiveFee t - packetLoss d)) := by
  have h := tendsto_finsetSum univ fun i _ =>
    (rowLogLimit d T Y t st hr ht i).const_mul (R (counts d.marked i.val))
  rw [Presentation.positiveFee, sum_subtype d.positiveMass
    (p := fun i => i ∈ d.positiveMass) (fun _ => Iff.rfl), ← sub_eq_add_neg]
  apply (((show Tendsto (fun _ : ℕ => d.rows.logdet) atTop (𝓝 d.rows.logdet) from tendsto_const_nhds).sub h).sub_const (packetLoss d)).congr'
  refine Eventually.of_forall fun k : ℕ => ?_
  dsimp only
  rw [logBridge d (st k) (hr.pad k),rTotal,packetLoss]
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  ring

end
end Erdos366.Skeleton.Neutral
