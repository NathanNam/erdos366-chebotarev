import M68MasterMulti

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
variable (E : Type) [Field E] [NumberField E]

/-- General tensor gate. Both inputs may vary with the world.
No rectangular window or share interval is used. -/
theorem tensor_gate (hκ : 0 < κ) (hf : Fits Z L (zoomed v.resPrime κ m f))
    (hg : Fits Z L (zoomed v.resPrime κ m g)) (hh : Fits Z L (zoomed v.resPrime κ m h))
    (hi : I ≤ c.I) (hj : J ≤ c.I) (he : EnergyLe I J c.J f g h)
    {x y : Ω.Val (fun j => Over E (T Z L j))}
    (hx : Ω.Has (pack E I hf).raw x) (hy : Ω.Has (pack E J hg).raw y) :
    Ω.Supplies c (pack E c.J hh) (x*y) := by
  have hd := div_pos (pow_pos (one_pos.trans (prime_gt v.resPrime)) m) hκ
  have hz : EnergyLe I J c.J (zoomed v.resPrime κ m f) (zoomed v.resPrime κ m g)
      (zoomed v.resPrime κ m h) := he.dilate hd
  obtain ⟨ty,by'⟩ := (has_multi Z).mp hy
  refine tensor_supplies Z E (World.supplies_bot_mul hi hj ((has_multi Z).mp hx).1 ty) ?_
  intro i
  have hstable := stable_multi Z E (master Z I hf) (stable_one Z I hf)
  have hx' (k : Over.Ix E) : Ω.Has (pack E I hf).raw
      (fun j ω => Over.r (Over.basis E k) * x j ω) :=
    (BProbe.has_pull.mp (hx.mono (BProbe.raw_mono
      (hstable fun _ => Over.r (Over.basis E k))))).2
  have gate (k : Over.Ix E) := master_gate Z hf hg hh hi hj hz
    (((has_multi Z).mp (hx' k)).2 i) (by' k)
  unfold World.Supplies at gate ⊢
  refine (World.has_sum (d := Finset.univ) (fun k _ => gate k)).congr
    (Eventually.of_forall fun j => funext fun ω => ?_)
  rw [Pi.mul_apply,Pi.mul_apply,Over.proj_mul_left,Finset.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Pi.mul_apply,Pi.mul_apply,mul_comm,mul_comm _ (x j ω)]

/-- The zero-height tensor profile is exactly a tap. -/
theorem tensor_zero (hκ : 0 < κ) (I : Sector) (L m : ℕ) :
    ∃ hg : Fits Z L (zoomed v.resPrime κ m (fun _ => 0)), pack E I hg = ⊥ := by
  have h0 : Fits Z L (zoomed v.resPrime κ m (fun _ => 0)) := by
    refine ⟨Window.const 0,fun r _ => ?_⟩
    have := Real.log_pos (prime_gt v.resPrime)
    simp only [zoomed,sub_zero,mul_zero]
    positivity
  refine ⟨h0,BProbe.cap_eq_zero.mp ?_⟩
  rw [pack_cap E I hκ h0]
  simp

theorem tensor_tap (hκ : 0 < κ) (hf : Fits Z L (zoomed v.resPrime κ m f))
    (hh : Fits Z L (zoomed v.resPrime κ m h))
    (hi : I ≤ c.I) (hj : J ≤ c.I) (he : EnergyLe I J c.J f (fun _ => 0) h)
    {x y : Ω.Val (fun j => Over E (T Z L j))}
    (hx : Ω.Has (pack E I hf).raw x) (hy : Ω.Has (Probe.tap 0 : Probe Z.series J _) y) :
    Ω.Supplies c (pack E c.J hh) (x*y) := by
  obtain ⟨hg,hg'⟩ := tensor_zero Z E hκ J L m
  refine tensor_gate Z E hκ hf hg hh hi hj he hx ?_
  rwa [hg',BProbe.raw_bot]

theorem tap_tensor (hκ : 0 < κ) (hg : Fits Z L (zoomed v.resPrime κ m g))
    (hh : Fits Z L (zoomed v.resPrime κ m h))
    (hi : I ≤ c.I) (hj : J ≤ c.I) (he : EnergyLe I J c.J (fun _ => 0) g h)
    {x y : Ω.Val (fun j => Over E (T Z L j))}
    (hx : Ω.Has (Probe.tap 0 : Probe Z.series I _) x) (hy : Ω.Has (pack E J hg).raw y) :
    Ω.Supplies c (pack E c.J hh) (x*y) := by
  rw [mul_comm]
  exact tensor_tap Z E hκ hg hh hj hi he.swap hy hx

end
end Erdos366.Gate
