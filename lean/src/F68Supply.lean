import F68Kill

namespace Erdos366.Frob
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

variable (Z) (I : Sector)
variable [IsGalois ℚ E] {s t : ℤ} {G H : Fontaine.Branch v.resPrime E}

/-- The same coefficient kills every profile lying under its level. -/
theorem supply_below (a : Plane) (B : Frame Z (l+1) m b)
    (hne : (s,G) ≠ (t,H)) (hu : u ≠ 0) (hk : 1 ≤ k) (hkj : k ≤ j)
    (hx : nu v.resPrime u ∈ Icc 0 (ceiling v.resPrime (l+1) m))
    (hd : nu v.resPrime u ≤ ((j-k+1:ℕ):ℝ) * contact s G t H)
    (hf : Window 0 f) (he : ∀ z, 0 < z → f z ≤ level b (nu v.resPrime u) z) :
    literalJet Z I (l+1) m ((slotXi (prism v.resPrime) t H)^k) a f ≤
      literalJet Z I (l+1) m ((slotXi (prism v.resPrime) s G)^j) a f := by
  have hfit := fits_under B hx hf he
  have hsub := dominated Z E B I hx hfit he
  have hcut := reverse_ann _ hsub (block_cut Z E B I hu hx)
  rw [base_shift,base_shift,Probe.shift_le_shift_iff,
    base_read I _ hfit,base_read I _ hfit]
  exact BProbe.raw_mono (BProbe.pull_mono _
    (under_cut Z I hne hu hk hkj hd _ hcut))

/-- Arbitrary common aligned profile, including a vanishing one.
No step approximation, energy slack, simplicity, or positive area is required. -/
theorem supply (a : Plane) (hκ : 0 < κ) (hm : L < m) (hL : 0 < L)
    (hne : (s,G) ≠ (t,H)) (hk : 1 ≤ k) (hkj : k ≤ j)
    (hf : Window 0 f)
    (hc : ∀ᵐ z ∂logHaar, z*f z ≤ ceiling v.resPrime L m)
    (hd : ∀ᵐ z ∂logHaar, z*f z ≤ ((j-k+1:ℕ):ℝ) * contact s G t H) :
    literalJet Z I L m ((slotXi (prism v.resPrime) t H)^k) a f ≤
      literalJet Z I L m ((slotXi (prism v.resPrime) s G)^j) a f := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  obtain ⟨z,hz,he⟩ := cutoff_value (v := v) hne (j-k+1) (l+1) m
  let B : Frame Z (l+1) m {w | 0 < w ∧ f w ≠ 0} := ⟨hκ,hm,hf.band⟩
  have hs : ∀ᵐ w ∂logHaar, w ∉ {u | 0 < u ∧ f u ≠ 0} → f w = 0 := by
    filter_upwards [logHaar_ae_pos] with w hw h using Classical.byContradiction fun ha => h ⟨hw,ha⟩
  have hb : ∀ᵐ w ∂logHaar, w ∈ {u | 0 < u ∧ f u ≠ 0} → w * f w ≤ nu v.resPrime z := by
    filter_upwards [hc,hd] with w hw hw' _ using (le_min hw hw').trans_eq he.symm
  obtain ⟨f',hf',hf₁,hf₂⟩ := clipped hf.band (height_nonneg _ z) hf hs hb
  have hp : literalJet Z I (l+1) m ((slotXi (prism v.resPrime) t H)^k) a f' ≤
      literalJet Z I (l+1) m ((slotXi (prism v.resPrime) s G)^j) a f' :=
    supply_below Z I a B hne hz hk hkj
      ⟨height_nonneg _ z,he.le.trans (min_le_left ..)⟩ (he.le.trans (min_le_right ..)) hf' hf₁
  rw [base_shift,base_shift] at hp ⊢
  rwa [base_ae Z I _ _ _ hκ hf hf' hf₂,base_ae Z I _ _ _ hκ hf hf' hf₂]

end
end Erdos366.Frob
