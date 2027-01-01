import R68Price
import R68Compatibility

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

theorem floor_sup (hκ : 0 < κ)
    (hm : l+1 < m) (hn : 1 ≤ n) (hl : j+n-1 ≤ l+1)
    (hb : IsBand b) (hf : Window 0 f) (hg : Window 0 g)
    (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0) (ht : ∀ᵐ z ∂logHaar, z ∉ b → g z = 0)
    (he : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ top v.resPrime n (l+1) m)
    (he' : ∀ᵐ z ∂logHaar, z ∈ b → z * g z ≤ top v.resPrime n (l+1) m) :
    baseJet Z I (l+1) m (monomial v.resPrime τ j) (f ⊔ g) =
      baseJet Z I (l+1) m (monomial v.resPrime τ j) f ⊔
      baseJet Z I (l+1) m (monomial v.resPrime τ j) g := by
  obtain ⟨z,β,hz,hx,htop,hc,hβ⟩ := top_pair (m := m) τ hn hl
  rw [← htop] at he he'
  obtain ⟨f',hf',h1,h2⟩ := clipped hb hx.le hf hs he
  obtain ⟨g',hg',h3,h4⟩ := clipped hb hx.le hg ht he'
  have heq : f ⊔ g =ᵐ[logHaar] f' ⊔ g' := by
    filter_upwards [h2,h4] with t h k
    simp only [Pi.sup_apply,h,k]
  have est (k : ℝ → ℝ) (h : ∀ t, 0 < t → k t ≤ level b (nu v.resPrime z) t) :
      ∀ t, 0 < t → t * k t ≤ nu v.resPrime z := fun t ht =>
    (mul_le_mul_of_nonneg_left (h t ht) ht.le).trans (level_energy b hx.le t ht)
  rw [base_ae (f := f ⊔ g) (g := f' ⊔ g') Z I _ _ _ hκ (hf.sup hg) (hf'.sup hg') heq,
    base_ae Z I _ _ _ hκ hf hf' h2,base_ae Z I _ _ _ hκ hg hg' h4]
  exact base_join Z I hκ hm hz hx hc (Nat.cast_nonneg j) hβ hf' hg' (est f' h1) (est g' h3)

theorem literal_sup (a : Plane) (hκ : 0 < κ)
    (hm : l+1 < m) (hn : 1 ≤ n) (hl : j+n-1 ≤ l+1)
    (hb : IsBand b) (hf : Window 0 f) (hg : Window 0 g)
    (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0) (ht : ∀ᵐ z ∂logHaar, z ∉ b → g z = 0)
    (he : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ top v.resPrime n (l+1) m)
    (he' : ∀ᵐ z ∂logHaar, z ∈ b → z * g z ≤ top v.resPrime n (l+1) m) :
    literalJet Z I (l+1) m (monomial v.resPrime τ j) a (f ⊔ g) =
      literalJet Z I (l+1) m (monomial v.resPrime τ j) a f ⊔
      literalJet Z I (l+1) m (monomial v.resPrime τ j) a g := by
  rw [base_shift,base_shift,base_shift,← Probe.shift_sup,floor_sup Z I τ hκ hm hn hl hb hf hg hs ht he he']

theorem literal_mono (a : Plane) (hκ : 0 < κ) (hm : l+1 < m)
    (hn : 1 ≤ n) (hj : j ≤ J) (hb : IsBand b) (hf : Window 0 f)
    (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (he : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ top v.resPrime n (l+1) m) :
    literalJet Z I (l+1) m (monomial v.resPrime τ j) a f ≤
      literalJet Z I (l+1) m (monomial v.resPrime τ J) a f := by
  obtain ⟨z,hz,hx,ht⟩ := top_value (L := l+1) (m := m) v.resPrime hn
  rw [← ht] at he
  rw [top_min] at ht
  obtain ⟨k,hk,hk',heq⟩ := clipped hb hx.le hf hs he
  have ha := fits_under (Z := Z) ⟨hκ,hm,hb⟩ ⟨hx.le,ht.le.trans (min_le_right ..)⟩ hk hk'
  rw [base_shift,base_shift,Probe.shift_le_shift_iff,base_ae Z I _ _ _ hκ hf hk heq,
    base_ae Z I _ _ _ hκ hf hk heq,base_read I _ ha,base_read I _ ha]
  exact BProbe.raw_mono (BProbe.pull_mono _ ((action Z E (l+1) m).ker_dvd
    (pow_dvd_pow _ hj) _))

end
end Erdos366.Rho
