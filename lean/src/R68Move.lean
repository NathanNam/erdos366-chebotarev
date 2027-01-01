import R68Ceiling
import R68Common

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

/-- The two compared frames need not themselves have a direct descent. -/
theorem compatible (a : Plane) (hκ : 0 < κ)
    (hm : l+1 < m) (hM : L+1 < M) (hL : l+1 ≤ L+1)
    (hn : 1 ≤ n) (hl : j+n-1 ≤ l+1)
    (hb : IsBand b) (hf : Window 0 f)
    (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (he : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ top v.resPrime n (l+1) m)
    (he' : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ top v.resPrime n (L+1) M) :
    (literalJet Z I (l+1) m (monomial v.resPrime τ j) a f).pull a (red Z E hL) =
    literalJet Z I (L+1) M (monomial v.resPrime τ j) a f := by
  obtain ⟨z,hz,hx,hz'⟩ := lower_top (l := l+1) (L := L+1) (m := m) (M := M) v.resPrime hn
  have ht : ∀ᵐ r ∂logHaar, r ∈ b → r * f r ≤ nu v.resPrime z := by
    rw [hz']
    filter_upwards [he,he'] with x h h' using fun hmem => le_min (h hmem) (h' hmem)
  obtain ⟨k,hk,hb',hk'⟩ := clipped hb hx.le hf hs ht
  rw [top_min,top_min] at hz'
  have h := (le_min_iff.mp hz'.le)
  have e1 := le_min_iff.mp h.1
  have e2 := le_min_iff.mp h.2
  rw [base_shift,base_shift,pull_shift_zero,base_ae Z I (l+1) m _ hκ hf hk hk',
    base_ae Z I (L+1) M _ hκ hf hk hk',
    fixed_compare Z I τ hκ hm hM hL hl hz hx e1.1 e1.2 e2.2 hb hk hb']

omit [IsGalois ℚ E] in
theorem base_floor (n m : ℕ) (α : (prism v.resPrime).R E) (f : ℝ → ℝ) :
    Probe.tap 0 ≤ baseJet Z I n m α f := Probe.tap_le_pull _ _ _

omit [IsGalois ℚ E] in
theorem id_pull (n m : ℕ) (α : (prism v.resPrime).R E) (a : Plane) (f : ℝ → ℝ) :
    (literalJet Z I n m α a f).pull a (red Z E (le_refl n)) = literalJet Z I n m α a f := by
  rw [base_shift,pull_shift_zero]
  congr 1
  refine le_antisymm (Probe.le_iff.mpr ?_) (Probe.le_iff.mpr ?_)
  · intro Ω x h
    refine World.has_pull.mpr ⟨h.mono (base_floor Z I n m α f),h.congr ?_⟩
    exact Eventually.of_forall fun _ => funext fun _ => (lower_self v.resPrime n _).symm
  · intro Ω x h
    refine (World.has_pull.mp h).2.congr ?_
    exact Eventually.of_forall fun _ => funext fun _ => lower_self v.resPrime n _

end
end Erdos366.Rho
