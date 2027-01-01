import R68Literal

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

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}

theorem kept (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E]
    (B : Frame Z (l+1) m b) (I : Sector) (hi : SimpleBand p b)
    (hx : X ∈ Icc 0 (ceiling v.resPrime (l+1) m)) :
    ((multi Z E (block B I hx)).pull (overLit Z E (l+1))).cap =
    (multi Z E (block B I hx)).cap := by
  apply BProbe.scale_inj Z.U I
  rw [BProbe.scale_cap,BProbe.scale_cap,← Probe.cap_zero,← Probe.cap_zero
      (multi Z E (block B I hx)).raw]
  exact tensor_saturation E B I hx (complete_band B.band (prime_gt _) hi)

theorem dominated (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E]
    (B : Frame Z (l+1) m b) (I : Sector)
    (hx : X ∈ Icc 0 (ceiling v.resPrime (l+1) m))
    (h : Fits Z (l+1) (zoomed v.resPrime κ m f))
    (he : ∀ z, 0 < z → f z ≤ level b X z) :
    pack E I h ≤ multi Z E (block B I hx) :=
  mono_multi Z E (fit_mono Z I h (fit B hx) fun _ hz => he _ (mul_pos (dilation B) hz))

theorem real_cap (Z : ScaledModel v κ) (B : Frame Z (l+1) m b) (I : Sector)
    (hu : u ≠ 0) (hx : 0 < nu v.resPrime u)
    (hc : nu v.resPrime u ≤ ceiling v.resPrime (l+1) m)
    (hr : 0 ≤ r) (hd : Dual v.resPrime (l+1) α β r (nu v.resPrime u))
    (hi : SimpleBand p b) (hf : Window 0 f) (he : ∀ z, 0 < z → f z ≤ level b (nu v.resPrime u) z)
    (h : Fits Z (l+1) (zoomed v.resPrime κ m f)) :
    (read I α h).cap = r * ∫ z, f z ∂logHaar := by
  have hle := dominated Z E B I ⟨hx.le,hc⟩ h he
  exact (BProbe.cap_pull_sub (overLit Z E (l+1))
    (((action Z E (l+1) m).ker_le α _).trans hle) (kept Z E B I hi _)).trans
    (limit_realizes B I hu hx hc hr hd hf he).2

theorem scalar_formula (Z : ScaledModel v κ) (I : Sector) (hκ : 0 < κ) (hm : l+1 < m)
    (hu : u ≠ 0) (hx : 0 < nu v.resPrime u)
    (hc : nu v.resPrime u ≤ ceiling v.resPrime (l+1) m)
    (hr : 0 ≤ r) (hd : Dual v.resPrime (l+1) α β r (nu v.resPrime u))
    (hf : Window 0 f) (he : ∀ z, 0 < z → z * f z ≤ nu v.resPrime u)
    (h : Fits Z (l+1) (zoomed v.resPrime κ m f)) :
    (action Z E (l+1) m).ker α (pack E I h) =
      (action Z E (l+1) m).star β (pack E I h) := by
  refine (limit_realizes (Z := Z) ⟨hκ,hm,hf.band⟩ I hu hx hc hr hd hf ?_).1
  intro z hz
  by_cases heq : f z = 0
  · rw [level,indicator_of_notMem (show z ∉ {z | 0 < z ∧ f z ≠ 0} from
      fun h' => h'.2 heq),heq]
  · rw [level,indicator_of_mem (show z ∈ {z | 0 < z ∧ f z ≠ 0} from ⟨hz,heq⟩),
      le_div_iff₀ hz,mul_comm]
    exact he z hz

end
end Erdos366.Rho
