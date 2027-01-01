import SK142Use

/-! Actual choices for the two successive eventually quantifiers.
These are availability checks, not claims of calibrated existence. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (b : Stage d)

theorem gapChoice (D : ℝ) : ∃ t, gaps d b D t := by
  have hb : ∀ᶠ c : ℝ in atTop, ∀ p : ↥b.pr, ∀ v : PPlace E p.val.val,
      ∀ i : Coord n S, ∀ k : Option S,
        2 + 2 * |w d b p.val v i| + 2 * ShortRows.delta d k < c := by
    simp only [Filter.eventually_all]
    intros
    exact eventually_gt_atTop _
  obtain ⟨c,hc0,hcD,hc⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and ((eventually_gt_atTop D).and hb)).exists
  let m := Finset.univ.sup d.form.priority
  let t := fun h => c * ((m:ℝ) + 1 - d.form.priority h)
  refine ⟨t, ?_⟩
  intro h z hz
  have hstep : c ≤ t h - z := by
    rcases hz with rfl | ⟨k,hk,rfl⟩
    · have hm : d.form.priority h ≤ m :=
        Finset.le_sup (f := d.form.priority) (Finset.mem_univ h)
      have hr : (d.form.priority h:ℝ) ≤ m := by exact_mod_cast hm
      dsimp [t]
      rw [sub_zero]
      exact le_mul_of_one_le_right hc0.le (by linarith only [hr])
    · have hk' : (d.form.priority h:ℝ) + 1 ≤ d.form.priority k := by
        exact_mod_cast (Nat.succ_le_of_lt hk)
      dsimp [t]
      rw [← mul_sub]
      exact le_mul_of_one_le_right hc0.le (by linarith only [hk'])
  exact ⟨hcD.trans_le hstep,hc0.trans_le hstep,fun p hp v i k =>
    (hc ⟨p,hp⟩ v i k).trans_le hstep⟩

theorem capChoice (t : Option S → ℝ) : ∀ᶠ U : ℝ in atTop, high d b t U := by
  have hb : ∀ᶠ U : ℝ in atTop, ∀ h : Option S, ∀ p : ↥b.pr,
      ∀ v : PPlace E p.val.val, ∀ i : Coord n S, t h + 1 + |w d b p.val v i| < U := by
    simp only [Filter.eventually_all]
    intros
    exact eventually_gt_atTop _
  filter_upwards [eventually_gt_atTop (0:ℝ),hb] with U hu h
  exact ⟨hu,fun k p hp v i => h k ⟨p,hp⟩ v i⟩

end
end Erdos366.Skeleton.Neutral
