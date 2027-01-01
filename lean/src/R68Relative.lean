import R68Pieces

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

def monomial (q : Nat.Primes) {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (τ : Fontaine.Branch q E) (j : ℕ) := (slotXi (prism q) 0 τ)^j

theorem relative (hκ : 0 < κ) (hm : l+1 < m) (hM : L+1 < M)
    (hmM : m ≤ M) (hd : l+1+(M-m) ≤ L+1)
    (hl : j+n-1 ≤ l+1) (hu : u ≠ 0) (hx : 0 < nu v.resPrime u)
    (hn : nu v.resPrime u ≤ (n:ℝ) * Real.log p)
    (hc : nu v.resPrime u ≤ ceiling v.resPrime (l+1) m)
    (hC : nu v.resPrime u ≤ ceiling v.resPrime (L+1) M)
    (hb : IsBand b) (hf : Window 0 f)
    (he : ∀ z, 0 < z → f z ≤ level b (nu v.resPrime u) z) :
    (baseJet Z I (l+1) m (monomial v.resPrime τ j) f).pull 0
      (red Z E (show l+1 ≤ L+1 by omega)) =
    baseJet Z I (L+1) M (monomial v.resPrime τ j) f := by
  have hn' : (p:ℝ)^(0:ℤ) * nu v.resPrime u ≤ (n:ℝ) * Real.log p := by
    rwa [zpow_zero,one_mul]
  obtain ⟨β,hβ⟩ := paired_series 0 τ hu hn' hl
  obtain ⟨γ,hγ⟩ := paired_series 0 τ hu hn' (show j+n-1 ≤ L+1 by omega)
  have e := Nat.add_sub_of_le hmM
  have ht := pieces_move (α := monomial v.resPrime τ j) (β := β) (γ := γ)
    Z I hκ hm (show L+1 < m+(M-m) by omega) hu hx hc
    (show nu v.resPrime u ≤ ceiling v.resPrime (L+1) (m+(M-m)) by rwa [e])
    (Nat.cast_nonneg j) hβ hγ (down p (l+1) (L+1) (M-m) hd) hb hf he
  rwa [e] at ht

end
end Erdos366.Rho
