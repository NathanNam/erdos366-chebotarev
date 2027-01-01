import R68Move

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

variable [IsGalois ℚ E]
variable (Z) (I : Sector) (τ : Fontaine.Branch v.resPrime E)

theorem shift_size (Z : ScaledModel v κ) (I : Sector)
    {X : Z.ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : BProbe Z.series I X) (a : Plane) :
    (P.raw.shift a).cap a = BProbe.scale Z.U I P.cap := by
  rw [Probe.cap,Probe.len_shift,add_sub_cancel_right,BProbe.scale_cap]

theorem top_pair (hn : 1 ≤ n) (hl : j+n-1 ≤ l+1) :
    ∃ (z : Tilt v.resPrime) (β : (prism v.resPrime).R E),
      z ≠ 0 ∧ 0 < nu v.resPrime z ∧ nu v.resPrime z = top v.resPrime n (l+1) m ∧
      nu v.resPrime z ≤ ceiling v.resPrime (l+1) m ∧
      Dual v.resPrime (l+1) (monomial v.resPrime τ j) β j (nu v.resPrime z) := by
  obtain ⟨z,hz,hx,ht⟩ := top_value (L := l+1) (m := m) v.resPrime hn
  have h := ht
  rw [top_min] at h
  obtain ⟨h1,h2⟩ := le_min_iff.mp h.le
  have he : (p:ℝ)^(0:ℤ) * nu v.resPrime z ≤ (n:ℝ) * Real.log p := by
    rwa [zpow_zero,one_mul]
  obtain ⟨β,hβ⟩ := paired_series 0 τ hz he hl
  exact ⟨z,β,hz,hx,ht,h2,hβ⟩

theorem literal_cap (a : Plane) (hκ : 0 < κ)
    (hm : l+1 < m) (hn : 1 ≤ n) (hl : j+n-1 ≤ l+1)
    (hb : IsBand b) (hf : Window 0 f)
    (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (he : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ top v.resPrime n (l+1) m) :
    let H := literalJet Z I (l+1) m (monomial v.resPrime τ j) a f
    let C := BProbe.scale Z.U I (j * ∫ z in b, f z ∂logHaar)
    H.cap a ≤ C ∧ (SimpleBand p b → H.cap a = C) ∧ (j = 0 → H = Probe.tap a) := by
  obtain ⟨z,β,hz,hx,ht,hc,hβ⟩ := top_pair (m := m) τ hn hl
  rw [← ht] at he
  obtain ⟨k,hk,hk',heq⟩ := clipped hb hx.le hf hs he
  have B : Frame Z (l+1) m b := ⟨hκ,hm,hb⟩
  have hkf := fits_under B ⟨hx.le,hc⟩ hk hk'
  have hcost := (limit_realizes B I hz hx hc (Nat.cast_nonneg j) hβ hk hk').2
  have hle : (read I (monomial v.resPrime τ j) hkf).cap ≤ j * ∫ r, k r ∂logHaar :=
    (BProbe.cap_pull_le _ _).trans_eq hcost
  dsimp only
  rw [base_shift,base_ae Z I _ _ _ hκ hf hk heq,base_read I _ hkf,shift_size,
    ← band_area hb hs,integral_congr_ae heq,BProbe.scale_le]
  refine ⟨hle,fun hi => congrArg _ (real_cap Z B I hz hx hc (Nat.cast_nonneg j) hβ hi hk hk' hkf),?_⟩
  intro hj
  have hbot := BProbe.cap_le_zero.mp (hle.trans_eq (by rw [hj,Nat.cast_zero,zero_mul]))
  rw [hbot,BProbe.raw_bot,Probe.shift_tap,zero_add]

end
end Erdos366.Rho
