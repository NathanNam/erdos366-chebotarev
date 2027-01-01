import C64End
import OAI.NumberTheory.Beal.JetBounds.Coefficients
import OAI.NumberTheory.Beal.ProbeCalculus.Push

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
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

variable {E : Type} [Field E] [NumberField E] {n k m : ℕ} {s : Set ℝ}

theorem stable_one (I : Sector) (h : Fits Z n f) : (master Z I h).Stable := by
  intro c
  choose t ht using fun i => onto Z n i (c i)
  apply BProbe.le_iff.mpr
  intro Ω x hx
  apply BProbe.has_pull.mpr
  refine ⟨hx.mono (master Z I h).floor,?_⟩
  obtain ⟨y,hy,rfl⟩ := (World.has_push (onto Z n)).mp hx
  obtain ⟨_,hy'⟩ := World.has_pull.mp
    (hy.mono (Z.win_pull_bilin_le h.win.toRadial (W.mul_op p n) t))
  refine (World.has_push (onto Z n)).mpr ⟨_,hy',funext fun i => funext fun ω => ?_⟩
  exact (map_mul (W.map (Red.mk p)) _ _).trans (congrArg (· * _) (ht i))

def multi (E : Type) [Field E] [NumberField E]
    (P : BProbe Z.series I (T Z n)) : BProbe Z.series I (fun j => Over E (T Z n j)) where
  raw := overBlock Z E P
  floor := Probe.tap_le_pull _ _ _
  bd := by
    have he := tensor_measure Z E P
    rw [Probe.cap_zero,Probe.cap_zero,P.len_raw] at he
    rw [← map_nsmul] at he
    exact ⟨_,he.le⟩

theorem has_multi {P : BProbe Z.series I (T Z n)}
    {Ω : World Z.series} {x : Ω.Val (fun j => Over E (T Z n j))} :
    Ω.Has (multi Z E P).raw x ↔
    Ω.Has (Probe.tap 0 : Probe Z.series I _) x ∧
      ∀ i, Ω.Has P.raw (fun j ω => Over.proj i (x j ω)) := by
  change Ω.Has (overBlock Z E P) _ ↔ _
  rw [overBlock,World.has_pull,World.has_pi]
  rfl

theorem stable_multi (E : Type) [Field E] [NumberField E] (P : BProbe Z.series I (T Z n))
    (h : P.Stable) : (multi Z E P).Stable := by
  intro c
  apply BProbe.le_iff.mpr
  intro Ω x hx
  obtain ⟨ht,hb⟩ := (has_multi Z).mp hx
  refine BProbe.has_pull.mpr ⟨ht,(has_multi Z).mpr ⟨BProbe.tap_map ht _,fun i => ?_⟩⟩
  have he (l : Over.Ix E) := (BProbe.has_pull.mp ((hb l).mono
    (BProbe.raw_mono (h fun j => Over.proj i (c j * Over.r (Over.basis E l)))))).2
  refine (World.has_sum (d := Finset.univ) (fun l _ => he l)).congr
    (Eventually.of_forall fun j => funext fun ω => ?_)
  change _ = Over.proj i (c j * x j ω)
  rw [Over.proj_mul_left, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

end
end Erdos366.Action
