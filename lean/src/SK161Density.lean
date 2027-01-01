import SK139Prime
import SK160End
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

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

/-- Convert the fixed-field exponential remainder at the smallest
allowed endpoint into a summable per-band polynomial error. -/
theorem old_density_decay {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ G : ℕ in atTop, C * Real.exp (-(c * Real.sqrt ((G:ℝ)/2))) ≤ tiny 4 G := by
  have ht : Tendsto (fun G : ℕ => c * Real.sqrt ((G:ℝ)/2)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const zero_lt_two)).const_mul_atTop hc
  have hv := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp ht).const_mul
    (16 * C / c^8)
  rw [mul_zero] at hv
  filter_upwards [eventually_ge_atTop 1,hv.eventually (ge_mem_nhds zero_lt_one)] with G hg hs
  have hG : (0:ℝ) < G := Nat.cast_pos.mpr hg
  rw [tiny,le_div_iff₀ (by positivity : 0 < (G:ℝ)^4)]
  refine le_trans (le_of_eq ?_) hs
  dsimp only [Function.comp_apply]
  rw [mul_pow,show Real.sqrt ((G:ℝ)/2)^8 = ((G:ℝ)/2)^4 by
    rw [show (8:ℕ) = 2 * 4 by rfl,pow_mul,Real.sq_sqrt (by positivity)]]
  field_simp
  ring

/-- Spectral 13227–13245. Only the interval part of the singleton
estimate from Windows 9.6 is used. The threshold precedes the
Frobenius element and both endpoints, including the unbounded upper one. -/
theorem old_density (h : Erdos366.Skeleton.Prime.Spectral96) (hi : Imaginary E) :
    ∀ᶠ G : ℕ in atTop, ∀ (σ : Gal(E/ℚ)) (x y : ℝ),
      Real.exp ((G:ℝ)/2) ≤ x → x ≤ y →
      Real.log (y/x) / (Module.finrank ℚ E:ℝ) - tiny 4 G ≤
        Erdos366.Skeleton.Prime.intervalSum {σ} (Set.Icc x y) := by
  let _ : IsTotallyComplex E := ⟨fun v => ⟨v.embedding, hi v.embedding, v.mk_embedding⟩⟩
  have hd : 1 < Module.finrank ℚ E := by
    have hp := Module.finrank_pos (R := ℚ) (M := E)
    have he := IsTotallyComplex.finrank E
    omega
  obtain ⟨c,C₁,C₂,hc,_,hC₂,hS⟩ := h E hi hd
  have hexp : Tendsto (fun G : ℕ => Real.exp ((G:ℝ)/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const zero_lt_two)
  filter_upwards [hexp.eventually (eventually_ge_atTop 2),old_density_decay hc C₂] with G hG he
  intro σ x y hx hxy
  have h2 : 2 ≤ x := hG.trans hx
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hl := (hS {σ} (Or.inr (card_singleton _))).2 (Set.Icc x y)
    (Set.nonempty_Icc.mpr hxy) Set.ordConnected_Icc ⟨x, fun _ hh => hh.1⟩ ⟨y, fun _ hh => hh.2⟩
    (by rwa [csInf_Icc hxy])
  rw [csInf_Icc hxy,card_singleton,Nat.cast_one,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hxy,integral_one_div_of_pos hx0 (hx0.trans_le hxy),
    one_div,inv_mul_eq_div] at hl
  have hm : C₂ * Real.exp (-c * Real.sqrt (Real.log x)) ≤ tiny 4 G := by
    rw [neg_mul]
    exact le_trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt ((Real.le_log_iff_exp_le hx0).mpr hx)) hc.le))) hC₂.le) he
  exact sub_le_iff_le_add.mpr (by linarith only [(abs_le.mp (hl.trans hm)).1])

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_density_decay
#print axioms Erdos366.Skeleton.Neutral.old_density
