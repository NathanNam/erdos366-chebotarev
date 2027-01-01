import H68Height
import H68Multi

namespace Erdos366.Raise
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
open Erdos366.Frob Erdos366.Tile

variable (Z) (I : Sector) {s : ℝ}

theorem cool_read (hs : 0 ≤ s) (hκ : 0 < κ) (hm : l+1 < m)
    (hu : u ≠ 0) (hx : 0 < nu v.resPrime u)
    (hc : nu v.resPrime u ≤ ceiling v.resPrime (l+1) m)
    (hr : 0 ≤ r) (hd : Dual v.resPrime (l+1) α β r (nu v.resPrime u))
    (hf : Window 0 f) (he : ∀ z, 0 < z → z * f z ≤ nu v.resPrime u)
    (h : Fits Z (l+1) (zoomed v.resPrime κ m f))
    (h' : Fits Z (l+1) (zoomed v.resPrime κ m (lowered s f))) :
    (read I α h).cool s = read I α h' := by
  have he' : ∀ z, 0 < z → z * lowered s f z ≤ nu v.resPrime u :=
    fun z hz => (mul_le_mul_of_nonneg_left (lower_le hs hf z hz) hz.le).trans (he z hz)
  unfold Rho.read
  rw [scalar_formula Z I hκ hm hu hx hc hr hd hf he h,
    scalar_formula Z I hκ hm hu hx hc hr hd (lower_win hs hf) he' h',
    BProbe.cool_pull,Coeff.cool_star,pack,pack,cool_multi Z E _ hs,
    cool_master I h h' hs (fun _ _ => rfl)]

/-- One coefficient, chosen at the common ceiling, handles the original
height and the height that remains after raising the floor. -/
theorem base_cool (hs : 0 ≤ s) (hκ : 0 < κ) (hm : l+1 < m)
    (hu : u ≠ 0) (hx : 0 < nu v.resPrime u)
    (hc : nu v.resPrime u ≤ ceiling v.resPrime (l+1) m)
    (hr : 0 ≤ r) (hd : Dual v.resPrime (l+1) α β r (nu v.resPrime u))
    (hf : Window 0 f) (he : ∀ z, 0 < z → z * f z ≤ nu v.resPrime u) :
    (baseJet Z I (l+1) m α f).shift (-up s) ⊔ Probe.tap 0 =
      baseJet Z I (l+1) m α (lowered s f) := by
  have h := fits_energy Z hκ hm ⟨hx.le,hc⟩ hf he
  have h' := fits_energy Z hκ hm ⟨hx.le,hc⟩ (lower_win hs hf)
    (fun z hz => (mul_le_mul_of_nonneg_left (lower_le hs hf z hz) hz.le).trans (he z hz))
  rw [base_read I α h,base_read I α h',← BProbe.raw_cool _ hs,
    cool_read Z I hs hκ hm hu hx hc hr hd hf he h h']

end
end Erdos366.Raise
