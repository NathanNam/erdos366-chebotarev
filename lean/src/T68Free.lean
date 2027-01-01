import T68Reduction

namespace Erdos366.Tile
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
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob

variable (Z) (I : Sector)
open scoped Classical

/-- A zero-cost literal contributes on any subset selected at the floor. -/
theorem free_value (P : BProbe Z.series I (fun i => Over E (T Z L i))) (m : ℕ)
    (y : ModO E (p^L)) (a : 𝓞 E) (hy : modO (p^L) a = y)
    (ha : rightO v.resPrime a ∈ ann (action Z E L m) P)
    (W : World Z.series) (x : W.Val (fun _ => ModO E (p^L)))
    (hx : W.Has (Probe.tap 0 : Probe Z.series I _) x) :
    W.Has P.raw (fun i w => if x i w = y then overLit Z E L i y else 0) := by
  let d : W.Val (fun i => Over E (T Z L i)) := fun i w => if x i w = y then 1 else 0
  have hg : W.Has (Probe.tap 0 : Probe Z.series I _) d :=
    hx.post_tap (fun i z => if z = y then (1 : Over E (T Z L i)) else 0)
  have h : W.Has (((action Z E L m).star (rightO v.resPrime a) P).raw) d := by
    rw [(mem_ann _ _ _).mp ha,BProbe.raw_bot]
    exact hg
  change W.Has (P.pull ((action Z E L m).act (rightO v.resPrime a))).raw d at h
  apply (BProbe.has_pull.mp h).2.congr
  filter_upwards [integer_action Z E L m a] with i hi
  funext w
  change (action Z E L m).rep (rightO v.resPrime a) i = overLit Z E L i (modO _ a) at hi
  rw [Coeff.act_apply,hi,hy]
  by_cases he : x i w = y <;> simp [d,he]

end
end Erdos366.Tile
