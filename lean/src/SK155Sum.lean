import SK155Peak
import FlagMaximum
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

open Erdos366.DMap
variable (s : ℕ → Stage d)

/-- A common statement for identity rows and flag rows, with the
preceding constraints kept fixed after choosing their order. -/
def LogLimits : Prop :=
  ∀ (h : Option S) (r : Coord n S → ℂ) (prev : (Coord n S → ℂ) → Prop),
    prev 0 → (∀ c : ℂ, ∀ w, prev w → prev (c • w)) → 0 < targetPeak d h r prev →
    Tendsto (fun k : ℕ => stageGS d (s k) h r prev + k)
      atTop (𝓝 (Real.log (targetPeak d h r prev)))

theorem stageLogs
    (hs : ∀ b τ (c : ℂ) w, rawQ d b τ (c • w) = ‖c‖^2 * rawQ d b τ w)
    (hu : ∀ τ : E →ₐ[ℚ] ℂ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ w : Coord n S → ℂ,
      |Real.exp (-2 * (k:ℝ)) * rawQ d (s k) τ w - qHex w| ≤ ε * qHex w) :
    LogLimits d s := by
  intro h r prev hz hm hp
  have lim (τ : E →ₐ[ℚ] ℂ) :=
    realPeakLimit (fun k => rawQ d (s k) τ) (fun _ => by simp [rawQ])
      (fun k => hs (s k) τ) (hu τ) (restrictTo d h prev) r ⟨fun _ _ => rfl,hz⟩
      (fun c w hw => ⟨fun j hj => by simp [hw.1 j hj],hm c w hw.2⟩) hp
  have he : (Module.finrank ℚ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have q := (tendsto_finsetSum univ (fun τ _ => lim τ)).div_const (Module.finrank ℚ E : ℝ)
  simp only [sum_add_distrib, sum_const, card_univ, AlgHom.card, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ he] at q
  exact q

theorem stageSymLimit (h : LogLimits d s) :
    Tendsto (fun k : ℕ => (∑ i : Fin (n+1), stageGS d (s k) none (symCoord i)
      (fun w => ∀ j : Fin (n+1), i < j → w (.inl j) = 0)) + (n+1:ℝ) * k)
      atTop (𝓝 (gram n)) := by
  obtain ⟨hp,hq⟩ := sym_target d (flag_formula d)
  have lim := tendsto_finsetSum univ fun (i : Fin (n+1)) _ =>
    h none (symCoord i)
      (fun w => ∀ j : Fin (n+1), i < j → w (.inl j) = 0) (by simp)
      (fun c w hw j hj => by simp [hw j hj]) (hp i)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, hq] at lim
  exact lim

theorem stageScalarLimit (h : LogLimits d s) (j : S) :
    Tendsto (fun k : ℕ => stageGS d (s k) (some j) (scalarCoord j) (fun _ => True) + k)
      atTop (𝓝 0) := by
  simpa only [scalar_peak,Real.log_one] using h (some j) (scalarCoord j) (fun _ => True)
    trivial (fun _ _ _ => trivial) (by rw [scalar_peak]; exact zero_lt_one)

theorem stageFlagLimit (h : LogLimits d s) (f : Fontaine93.Flag) (i : Fin (n+1)) :
    Tendsto (fun k : ℕ => stageGS d (s k) none (flagRow f i)
      (fun w => ∀ j : Fin (n+1), i < j → (∑ a, flagRow f j a * w a) = 0) + k)
      atTop (𝓝 (gs n (flagHeight f) i.val)) := by
  rw [← (flag_formula d f i).2]
  refine h none (flagRow f i) _ ?_ ?_ (flag_formula d f i).1
  · simp
  · intro c w hw j hj
    simp only [Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm (flagRow f j _) c, ← Finset.mul_sum, hw j hj, mul_zero]

theorem stageCenteredLimit (h : LogLimits d s) (f : Fontaine93.Flag) (u : ℝ) :
    Tendsto (fun k : ℕ => ∑ i : Fin (n+1), u * ((i.val:ℝ)-n/2) * stageGS d (s k) none
      (flagRow f i) (fun w => ∀ j : Fin (n+1), i < j → (∑ a, flagRow f j a * w a) = 0))
      atTop (𝓝 (flagSum n u (flagHeight f))) := by
  have l := tendsto_finsetSum univ fun (i : Fin (n+1)) _ =>
    (stageFlagLimit d s h f i).const_mul (u * ((i.val:ℝ)-n/2))
  unfold flagSum
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [mul_add, sum_add_distrib, cancel_shift, add_zero] at l
  exact l

end
end Erdos366.Skeleton.Neutral
