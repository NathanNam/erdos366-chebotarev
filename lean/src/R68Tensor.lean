import R68Master
import R68Coeff

namespace Erdos366.Rho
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
open Erdos366.Cyclic
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

def across (Z : ScaledModel v κ) (E : Type) [Field E] (ρ : Down p n N d) (i : Z.ι) :=
  (overMap E (ρ.r (Red p (Z.R i)))).toAddMonoidHom

theorem multi_pull (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E]
    (ρ : Down p n N d) {P : BProbe Z.series I (T Z n)} {Q : BProbe Z.series I (T Z N)}
    (h : P.pull (small Z ρ) ≤ Q) :
    (multi Z E P).pull (across Z E ρ) ≤ multi Z E Q := by
  apply BProbe.le_iff.mpr
  intro Ω x hx
  obtain ⟨ht,hy⟩ := (has_multi Z).mp hx
  refine BProbe.has_pull.mpr ⟨ht,(has_multi Z).mpr ⟨BProbe.tap_map ht _,fun t => ?_⟩⟩
  have he := (BProbe.has_pull.mp ((hy t).mono (BProbe.raw_mono h))).2
  refine he.congr (Eventually.of_forall fun i => funext fun ω => ?_)
  exact (overMap_proj E (ρ.r (Red p (Z.R i))) t (x i ω)).symm

theorem star_pull (Z : ScaledModel v κ) (ρ : Down p n N d)
    (m : ℕ) (a : (prism v.resPrime).R E)
    (P : BProbe Z.series I (fun i => Over E (T Z n i))) :
    (action Z E N (m+d)).star a (P.pull (across Z E ρ)) =
      ((action Z E n m).star a P).pull (across Z E ρ) := by
  rw [Coeff.star,Coeff.star,BProbe.pull_pull,BProbe.pull_pull]
  apply BProbe.pull_congr
  filter_upwards [action_compat Z E m d ρ.le (fun i => ρ.r (Red p (Z.R i)))
    (fun i => ρ.red Red.cast_self) a] with i hi
  intro x
  change overMap E (ρ.r (Red p (Z.R i))) ((action Z E N (m+d)).rep a i * x) =
    (action Z E n m).rep a i * overMap E (ρ.r (Red p (Z.R i))) x
  rw [map_mul,hi]

theorem kernel_pull (Z : ScaledModel v κ) (ρ : Down p n N d)
    (a : (prism v.resPrime).R E)
    (h : Fits Z n (zoomed v.resPrime κ m f))
    (h' : Fits Z N (zoomed v.resPrime κ (m+d) f)) :
    ((action Z E n m).ker a (pack E I h)).pull (across Z E ρ) ≤
      (action Z E N (m+d)).ker a (pack E I h') := by
  refine (action Z E N (m+d)).le_ker.mpr ⟨?_,?_⟩
  · exact (BProbe.pull_mono _ ((action Z E n m).ker_le a _)).trans
      (multi_pull Z E ρ (master_pull Z ρ I h h'))
  · rw [star_pull,Coeff.kill_ker,BProbe.pull_bot]

end
end Erdos366.Rho
