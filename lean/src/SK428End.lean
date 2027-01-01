import SK289Quote
import OAI.NumberTheory.Beal.Sensor.FormulaLimit
import OAI.NumberTheory.Beal.Sensor.Depth
import OAI.NumberTheory.Beal.Sensor.Reduction

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open WindowPrice Sensor Profile Asymptotic
open OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open OAI.NumberTheory.Beal.ProbeCalculus.World
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : WindowPrice.Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : WindowPrice.Mux.Schedule P v κ} {T : ℝ}


set_option maxHeartbeats 8700000
set_option maxRecDepth 14000

open WindowPrice.Mux


open MeasureTheory Topology WindowPrice.Mux.Schedule
variable (S : P.Schedule v κ)

/- Adapted from the local Sensor/FormulaLimit.lean schedule proof.
   Its intermediate statements are internal to the upstream module. -/
def path428 (i : D) (a : P.Piece i) : Trajectory N where
  B := P.base i
  h := S.h
  pos := S.pos
  off := if a.val = (P.win i).cut.J then P.start i else N
  large := by split; exact (P.start_gt i).le; exact le_rfl
  top j := if a.val = (P.win i).cut.J then Fin.lastCases 0 (P.top i) j else 0
  last := by simp

omit [NumberField K] in
theorem curve428 (T : ℝ) (g : Fin (N+1) → ℝ) (i : D) (a : P.Piece i) :
    P.curve S.h T g i a = (path428 S i a).curve g T := by
  unfold WindowPrice.Mux.curve Trajectory.curve
  congr 1
  funext j
  dsimp only [level, path428]
  split; rfl; rw [add_zero]

omit [NumberField K] in
theorem off428 (i : D) : (path428 S i (P.core i)).off = P.start i := by
  simp [path428, core]

theorem sent428 (T : ℝ) (lower : Bool) (i : D) (j : Fin N) :
    S.depth T lower i j =
      (path428 S i (P.core i)).sent (S.γ i) (S.η i) lower j T := by
  rw [Trajectory.sent, off428, Schedule.depth, Schedule.curve, curve428]
  rfl

theorem target428 (i : D) (j : Fin N) :
    S.target i j =
      (path428 S i (P.core i)).target (S.γ i) (S.η i) j := by
  have he : S.γ i j.castSucc - S.η i j = S.δ i + (P.win i).slope v κ := by
    unfold γ η
    ring
  rw [Trajectory.target, he, Schedule.target]
  simp [path428, band, core]

theorem ok428 [Finite D] : ∀ᶠ T in atTop, S.OK T := by
  have hcurve (f : D → Fin (N+1) → ℝ) :
      ∀ᶠ T in atTop, ∀ i a, (P.curve S.h T (f i) i a).Valid := by
    simp_rw [curve428 S]
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ => Trajectory.eventually_curve ..
  have hport : ∀ᶠ T in atTop, ∀ i, (S.port T i).Valid :=
    eventually_all.mpr fun i =>
      Trajectory.eventually_port _ ((off428 S) i).le (S.η i)
  have hw : ∀ᶠ T in atTop, ∀ l i j, Window 0 (S.depth T l i j) := by
    simp_rw [sent428]
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => Trajectory.eventually_window ..
  have he : ∀ᶠ T in atTop, ∀ i j a, a ≠ P.core i → ∀ r, 0 < r →
      (S.curve T i a).cap r ≤ (S.port T i).line j r := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun a => eventually_all.mpr fun ha => ?_
    have ho : (path428 S i a).off < P.start i := by
      have hne : a.val ≠ (P.win i).cut.J := fun h => ha (Subtype.ext h)
      simpa [path428, hne] using P.start_gt i
    simp_rw [Schedule.curve, curve428 S]
    exact Trajectory.eventually_exterior _ (S.γ i) (S.η i) j ho
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt S.pos S.δ S.β,
    hcurve S.γ, hcurve 0, hport, hw, he]
    with T ht hs hc hn hp hw he
  exact ⟨ht, hs, hc, hn, hp, hw, fun i j _ => he i j _⟩

theorem slot428 (lower : Bool) (i : D) (j : Fin N) :
    Tendsto (fun T => S.slotErr T lower i j) atTop (𝓝 0) := by
  unfold slotErr
  simp_rw [sent428, target428]
  simpa only [mul_zero] using
    (Trajectory.tends_sent ..).const_mul (P.win i).cut.J.mass

theorem sum428 {ι : Type} [Fintype ι] (f : ℝ → ι → ℝ)
    (h : ∀ j, Tendsto (fun T => f T j) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ j, f T j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ (fun j _ => h j)

theorem errors428 [Fintype D] [Fintype J] (lower : Bool) :
    Tendsto (fun T => S.error T lower) atTop (𝓝 0) :=
  sum428 _ fun _ => sum428 _ fun _ => sum428 _ ((slot428 S) lower _)


variable [Fintype J] [Fintype D]

theorem margin428 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, S.OK T ∧ S.error T false + S.error T true ≤ ε := by
  have h : Tendsto (fun T => S.error T false + S.error T true) atTop (𝓝 0) := by
    simpa only [add_zero] using (errors428 S false).add (errors428 S true)
  exact (ok428 S).and (h.eventually (ge_mem_nhds hε))

variable [Finite X] [Nonempty X]

theorem bound428 [Profiles] [Bose] [Costs] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, S.OK T ∧ ∀ (L : ScaledModel v κ) (R : S.Run T L) (a : Asymptotic L.u),
      a ≤ R.raw + (const L.u (S.error T false) + const L.u (S.error T true)) →
      a - P.baseline S.h T L R.b ≤
        const L.u (((if R.live then P.cost L S.δ else 0) - P.correction v κ S.β) + ε) := by
  have he : ε/2 + ε/2 = ε := add_halves ε
  filter_upwards [margin428 S (half_pos hε),
    (WindowPrice.sensorFormula P).1 v κ S.pos S.δ S.β (half_pos hε)] with T ht hT
  refine ⟨ht.1, ?_⟩
  intro L R a ha
  have hr := (abs_le.mp (hT R.live L R.b R.scale R.e R.σ R.emb R.z R.av)).2
  let b := (if R.live then P.cost L S.δ else 0) - P.correction v κ S.β
  have hw : a ≤ R.raw + const L.u (ε/2) := by
    rw [← map_add] at ha
    exact ha.trans (add_le_add le_rfl (const_le.mpr ht.2))
  have hc : R.raw - P.baseline S.h T L R.b ≤ const L.u (ε/2) + const L.u b :=
    sub_le_iff_le_add.mp hr
  calc
    _ ≤ R.raw + const L.u (ε/2) - P.baseline S.h T L R.b := sub_le_sub hw le_rfl
    _ = R.raw - P.baseline S.h T L R.b + const L.u (ε/2) := by abel
    _ ≤ (const L.u (ε/2) + const L.u b) + const L.u (ε/2) := add_le_add hc le_rfl
    _ = const L.u (b + ε) := by rw [← map_add, ← map_add, add_comm (ε/2) b, add_assoc, he]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.path428
#print axioms Erdos366.Skeleton.Neutral.curve428
#print axioms Erdos366.Skeleton.Neutral.off428
#print axioms Erdos366.Skeleton.Neutral.sent428
#print axioms Erdos366.Skeleton.Neutral.target428
#print axioms Erdos366.Skeleton.Neutral.ok428
#print axioms Erdos366.Skeleton.Neutral.slot428
#print axioms Erdos366.Skeleton.Neutral.sum428
#print axioms Erdos366.Skeleton.Neutral.errors428
#print axioms Erdos366.Skeleton.Neutral.margin428
#print axioms Erdos366.Skeleton.Neutral.bound428
