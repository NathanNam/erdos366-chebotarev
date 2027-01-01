import R68Cap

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

theorem bound_support (_hf : Window 0 f) (he : ∀ z, 0 < z → z * f z ≤ X) :
    ∀ z, 0 < z → f z ≤ level {r | 0 < r ∧ f r ≠ 0} X z := by
  intro z hz
  by_cases heq : f z = 0
  · rw [level,indicator_of_notMem (show z ∉ {z | 0 < z ∧ f z ≠ 0} from
      fun h' => h'.2 heq),heq]
  · rw [level,indicator_of_mem (show z ∈ {z | 0 < z ∧ f z ≠ 0} from ⟨hz,heq⟩),
      le_div_iff₀ hz,mul_comm]
    exact he z hz

theorem fits_energy (Z : ScaledModel v κ) (hκ : 0 < κ) (hm : l+1 < m)
    (hx : X ∈ Icc 0 (ceiling v.resPrime (l+1) m))
    (hf : Window 0 f) (he : ∀ z, 0 < z → z * f z ≤ X) :
    Fits Z (l+1) (zoomed v.resPrime κ m f) :=
  fits_under (Z := Z) ⟨hκ,hm,hf.band⟩ hx hf (bound_support hf he)

theorem energy_join (hf : ∀ z, 0 < z → z * f z ≤ X)
    (hg : ∀ z, 0 < z → z * g z ≤ X) :
    ∀ z, 0 < z → z * (f ⊔ g) z ≤ X := by
  intro z hz
  rw [Pi.sup_apply,mul_max_of_nonneg _ _ hz.le]
  exact max_le (hf z hz) (hg z hz)

theorem read_join (Z : ScaledModel v κ) (I : Sector) (hκ : 0 < κ) (hm : l+1 < m)
    (hu : u ≠ 0) (hx : 0 < nu v.resPrime u)
    (hc : nu v.resPrime u ≤ ceiling v.resPrime (l+1) m)
    (hr : 0 ≤ r) (hd : Dual v.resPrime (l+1) α β r (nu v.resPrime u))
    (hf : Window 0 f) (hg : Window 0 g)
    (e : ∀ z, 0 < z → z * f z ≤ nu v.resPrime u)
    (e' : ∀ z, 0 < z → z * g z ≤ nu v.resPrime u)
    (h : Fits Z (l+1) (zoomed v.resPrime κ m f))
    (h' : Fits Z (l+1) (zoomed v.resPrime κ m g))
    (H : Fits Z (l+1) (zoomed v.resPrime κ m (f ⊔ g))) :
    read I α H = read I α h ⊔ read I α h' := by
  have join : pack E I H = pack E I h ⊔ pack E I h' := by
    unfold pack
    rw [← join_multi,← join_master]
    rfl
  unfold read
  rw [scalar_formula Z I hκ hm hu hx hc hr hd hf e h,
    scalar_formula Z I hκ hm hu hx hc hr hd hg e' h',
    scalar_formula Z I hκ hm hu hx hc hr hd (hf.sup hg) (energy_join e e') H,
    join,Coeff.star_sup,BProbe.pull_sup]

theorem read_congr (Z : ScaledModel v κ) (I : Sector) (α : (prism v.resPrime).R E)
    (hκ : 0 < κ) (hf : Window 0 f) (hg : Window 0 g) (e : f =ᵐ[logHaar] g)
    (h : Fits Z n (zoomed v.resPrime κ m f))
    (h' : Fits Z n (zoomed v.resPrime κ m g)) :
    read I α h = read I α h' := by
  have hh : pack E I h = pack E I h' := BProbe.raw_injective (unshifted_ae Z E n m I hκ hf hg e)
  rw [read,read,hh]

end
end Erdos366.Rho
