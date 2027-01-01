import F68Bound
import F68Supply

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

variable (Z) (I : Sector) [IsGalois ℚ E]
variable (ι : E →+* ℂ_[v.resPrime]) (τ : Gal(E/ℚ)) {i : ℕ}

theorem at_shift (a : ℝ) (hκ : 0 < κ)
    (hJ : 1 ≤ J) (hn : 1 ≤ n) (hk : k ≤ J) (hl : J+n-1 ≤ L) (hm : L < m)
    (hf : Window 0 f) (he : ∀ᵐ z ∂logHaar, z * f z ≤ top v.resPrime n L m) (i : ℕ) :
    arithmetic Z I ι τ a k L m f =
      literalJet Z I L m ((slotXi (prism v.resPrime) (i:ℤ) (branchOf (v := v) ι τ))^k)
        (up a) (fun z => f ((p:ℝ)^i * z)) := by
  have hs : ∀ᵐ z ∂logHaar, z ∉ {x | 0 < x ∧ f x ≠ 0} → f z = 0 := by
    filter_upwards [logHaar_ae_pos] with z hz hz' using Classical.byContradiction fun h => hz' ⟨hz,h⟩
  have h := alignment (M := m+i) (m := m) Z I ι τ a i (by omega)
    hκ hJ hn hk hl hm (by omega) hf.band hf hs (he.mono fun _ h _ => h)
    (he.mono fun _ h _ => h.trans (top_mono _ (Nat.le_add_right m i) _ _))
  simpa only [zpow_natCast] using h

/-- Literal transfer between distinct aligned branches. The hypotheses are
on the original frequency, while the comparison uses one common master. -/
theorem at_contact (σ : Gal(E/ℚ)) (a : ℝ) (hi : 1 ≤ i)
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hkj : k ≤ j) (hj : j ≤ J)
    (hl : J+n-1 ≤ L) (hm : L < m)
    (hf : Window 0 f)
    (he : ∀ᵐ z ∂logHaar, z * f z ≤ top v.resPrime n L m)
    (hc : contact 0 (branchOf (v := v) ι σ) (i:ℤ) (branchOf (v := v) ι τ) =
      (p:ℝ)^(-(i:ℤ)) * X)
    (hd : ∀ᵐ z ∂logHaar, z * f z ≤ ((j-k+1:ℕ):ℝ) * X) :
    let V := arithmetic Z I ι τ a k L m f
    let U := arithmetic Z I ι σ a j L m (fun z => f ((p:ℝ)^i*z))
    V ≤ U ∧ (k = j → V = U) := by
  dsimp only
  rw [at_shift Z I ι τ a hκ hJ hn (hkj.trans hj) hl hm hf he i]
  let G := branchOf (v := v) ι σ
  let H := branchOf (v := v) ι τ
  have hne : ((0:ℤ),G) ≠ ((i:ℤ),H) := fun h =>
    (show (0:ℤ) ≠ i by omega) (Prod.mk.inj h).1
  have hf' := hf.dilate (pow_pos (zero_lt_one.trans (prime_gt v.resPrime)) i)
  have hh := down_precision v.resPrime i he
  rw [top_min] at hh
  have hb := hh.mono fun _ h => h.trans (min_le_right ..)
  have ht := down_contact v.resPrime i hc hd
  have hL : 0 < L := by omega
  have hle := supply Z I (up a) hκ hm hL hne hk hkj hf' hb ht
  refine ⟨hle,?_⟩
  intro h
  subst k
  apply le_antisymm hle
  exact supply Z I (up a) hκ hm hL hne.symm hk le_rfl hf' hb
    (by rw [contact_symm]; exact ht)

end
end Erdos366.Frob
