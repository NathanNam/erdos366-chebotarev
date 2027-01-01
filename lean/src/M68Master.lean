import X68Source
import OAI.NumberTheory.Beal.JetBounds.Gate

namespace Erdos366.Gate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I J : Sector} {f g h : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Erdos366.Columns Erdos366.Action Erdos366.Cyclic
attribute [local instance] Erdos366.Columns.library_profiles
variable {L m : ℕ} {Ω : World Z.series} {c : Cut}

/-- On a fragment, passing to the Witt quotient retains the ambient floor tap. -/
theorem master_focus (hh : Fits Z L h) (c : Cut)
    (x : Ω.Val (fun i => W p L (Z.R i))) :
    Ω.Has (Z.view c (W.shape p L) 0 h) x ↔
      Ω.Has (Probe.tap 0 : Probe Z.series c.I _) x ∧
      Ω.Supplies c (master Z c.J hh) (fun i ω => reduce Z L i (x i ω)) := by
  unfold World.Supplies
  rw [ScaledModel.view,up_zero,← Columns.descend Z hh,
    ← Probe.pull_focus _ _ _ c.le,World.has_pull]
  rfl

/-- Master product gate for general windows on arbitrary input sectors.
The fragment c.J is the output sector, with c.I as ambient sector. -/
theorem master_gate (hf : Fits Z L f) (hg : Fits Z L g) (hh : Fits Z L h)
    (hi : I ≤ c.I) (hj : J ≤ c.I) (he : EnergyLe I J c.J f g h)
    {x y : Ω.Val (T Z L)}
    (hx : Ω.Has (master Z I hf).raw x) (hy : Ω.Has (master Z J hg).raw y) :
    Ω.Supplies c (master Z c.J hh) (x*y) := by
  obtain ⟨x',hx',rfl⟩ := (World.has_push (onto Z L)).mp hx
  obtain ⟨y',hy',rfl⟩ := (World.has_push (onto Z L)).mp hy
  have hz := Z.has_view_bilin (c := c) hf.win.toRadial hg.win.toRadial hh.win.toRadial
    hi hj he (W.mul_op p L) hx' hy'
  refine ((master_focus Z hh c _).mp hz).2.congr (Eventually.of_forall fun i => funext fun ω => ?_)
  exact map_mul (W.map (Red.mk p)) (x' i ω) (y' i ω)

end
end Erdos366.Gate
