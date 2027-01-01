import A64Tensor

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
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
variable {E : Type} [Field E] [NumberField E] {n l m j k : ℕ} {b : Set ℝ}
variable {Z} (B : Frame Z (l+1) m b)
variable {s t : ℤ} {g h : Fontaine.Branch v.resPrime E}
variable {u d : Tilt v.resPrime}

theorem scalar_pull (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E]
    (P : BProbe Z.series I (T Z n)) (hp : P.Stable) :
    (multi Z E P).pull (fun _ => Over.l.toAddMonoidHom) ≤ P := by
  apply BProbe.le_iff.mpr
  intro Ω x hx
  have ht := hx.mono P.floor
  refine BProbe.has_pull.mpr ⟨ht,(has_multi Z).mpr ⟨BProbe.tap_map ht _,fun d => ?_⟩⟩
  have hr := (BProbe.has_pull.mp (hx.mono (BProbe.raw_mono
    (hp (fun i => Over.proj d (1 : Over E (T Z n i))))))).2
  refine hr.congr (Eventually.of_forall fun i => funext fun ω => ?_)
  change Over.proj d (1 : Over E (T Z n i)) * x i ω = Over.proj d (Over.l (x i ω))
  rw [mul_comm,← Over.proj_l_mul,mul_one]

theorem combine (Z : ScaledModel v κ)
    (Q : BProbe Z.series I (fun j => Over E (T Z n j)))
    (hc : ∀ d : Over.Ix E, ∀ (Ω : World Z.series) (x : Ω.Val (T Z n)),
        Ω.Has (Probe.tap 0 : Probe Z.series I _) x →
        Ω.Has Q.raw (fun i ω => Over.l (x i ω) * Over.r (Over.basis E d))) : Q = ⊥ := by
  rw [← le_bot_iff]
  apply BProbe.le_iff.mpr
  intro Ω x hx
  have ht : Ω.Has (Probe.tap 0 : Probe Z.series I _) x := hx
  have hh (d : Over.Ix E) := hc d Ω _ (BProbe.tap_map ht (fun _ => Over.proj d))
  refine (World.has_sum (d := Finset.univ) (fun d _ => hh d)).congr
    (Eventually.of_forall fun i => funext fun ω => ?_)
  rw [Finset.sum_apply,Finset.sum_apply]
  exact Over.sum (x i ω)

end
end Erdos366.Cyclic
