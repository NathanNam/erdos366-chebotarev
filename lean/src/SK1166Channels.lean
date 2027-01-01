import SK1163Restore
import SK941End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
set_option maxHeartbeats 6500000
set_option maxRecDepth 42000
variable {N : ℕ} {S B r : ℝ}
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} {M : ScaledModel v κ} [WindowLaws M] {I : Sector}
    {c : Sensor.Curve N} {p : Sensor.Port N} {l : Fin (N+1) → ℝ}
open WindowPrice.Mux.Schedule.Run

def band1166 (l : Fin (N+1) → ℝ) (j : Fin N) (a : ℝ) :=
  rise 0 a (Set.Ico (l j.castSucc) (l j.succ))

def kept1166 (c : Sensor.Curve N) (p : Sensor.Port N) (l : Fin (N+1) → ℝ)
    (j : Fin N) (r : ℝ) :=
  min (band1166 l j (c.level j.castSucc) r)
    (max (band1166 l j (p.level j) r) (max 0 (p.channel c true j r - p.slope j / r)))

theorem window1166 (hc : c.Valid) (hp : p.Valid) (hl : ∀ i, 0 < l i)
    (j : Fin N) : Window 0 (kept1166 c p l j) := by
  have h := isBand_Ico (hl j.castSucc) (l j.succ)
  have f := h.window_rise 0 (c.level j.castSucc)
  have g := h.window_rise 0 (p.level j)
  have e := f.toRadial.inf (g.toRadial.sup ((p.radial_channel true j hc).tilt (hp.slope j)))
  exact f.of_le e.measurable (fun _ hr => e.le hr) (fun _ _ => min_le_left ..)

/- 3809–3817. Recover one input from the actual sum, retaining all
other inputs in the same world. This is independent of their coupling. -/
theorem pull1166 (hc : c.Valid) (hp : p.Valid) (hl : ∀ i, 0 < l i)
    {W : World M.series} (x : Fin N → W.Val M.R)
    (u : Fin N → ∀ k, M.R k) (hv : ∀ i, M.Val (u i) (p.slope i))
    (hx : ∀ i, W.Typed I (x i)) (ht : ∀ i, W.At (up (p.level i)) (x i))
    (hm : W.Has (M.view (Cut.full I) .id 0 c.cap)
       (∑ i, fun k w => u i k * x i k w)) (j : Fin N) :
    W.Has (M.view (Cut.full I) .id 0 (kept1166 c p l j)) (x j) := by
  have hch := p.radial_channel true j hc
  have hslot : W.Has (M.view (Cut.full I) .id 0 (p.channel c true j))
      (fun k w => u j k * x j k w) := by
    refine has_of_sum (f:=fun i k w => u i k * x i k w) j
      (hm.mono (M.view_mono hch hc.radial_cap (fun _ => p.channel_le true j hc))) ?_
    exact fun i hi => has_mul_auto hch (hp.level i) (hv i) (hx i) (ht i)
      (fun _ => hp.listen_other j hi)
  have hband : Radial 0 (band1166 l j (p.level j)) :=
    ((isBand_Ico (hl j.castSucc) (l j.succ)).window_rise _ _).toRadial
  have htilt := hch.tilt (hp.slope j)
  apply World.Has.mono _ (M.view_mono (window1166 hc hp hl j).toRadial
      (hband.sup htilt) (fun _ _ => min_le_right ..))
  rw [← M.view_sup hband htilt,has_sup]
  constructor
  · refine tap941 hband (hp.level j) ?_ (hx j) (ht j)
    intro r _
    unfold band1166 rise
    split
    · exact max_le (hp.level j) le_rfl
    exact hp.level j
  · rw [← M.view_pull_scale hch (hv j),has_pull]
    exact ⟨has_tap.mpr ⟨hx j,(ht j).cool (by simp [hp.level j])⟩,hslot⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.band1166
#print axioms Erdos366.Skeleton.Neutral.kept1166
#print axioms Erdos366.Skeleton.Neutral.window1166
#print axioms Erdos366.Skeleton.Neutral.pull1166
