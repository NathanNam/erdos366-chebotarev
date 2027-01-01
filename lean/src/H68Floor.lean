import H68Read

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

variable (Z) (I : Sector) {s : ℝ} [IsGalois ℚ E]
variable (τ : Fontaine.Branch v.resPrime E)

theorem ae_lower (hs : 0 ≤ s) (hκ : 0 < κ) (hm : L < m) (hn : 1 ≤ n) (hL : 0 < L) (hl : j+n-1 ≤ L)
    (hb : IsBand b) (hf : Admissible b (top v.resPrime n L m) f) :
    (baseJet Z I L m (monomial v.resPrime τ j) f).shift (-up s) ⊔ Probe.tap 0 =
      baseJet Z I L m (monomial v.resPrime τ j) (lowered s f) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  obtain ⟨z,β,hz,hx,htop,hc,hβ⟩ := top_pair (m := m) τ hn hl
  have he := hf.2.2
  rw [← htop] at he
  obtain ⟨f',hf',h1,h2⟩ := clipped hb hx.le hf.1 hf.2.1 he
  have h3 : ∀ t, 0 < t → t * f' t ≤ nu v.resPrime z := fun t ht =>
    (mul_le_mul_of_nonneg_left (h1 t ht) ht.le).trans (level_energy b hx.le t ht)
  have h4 : lowered s f =ᵐ[logHaar] lowered s f' :=
    h2.mono fun t ht => by simp only [lowered,ht]
  rw [base_ae Z I _ _ _ hκ hf.1 hf' h2,base_ae Z I _ _ _ hκ
    (lower_win hs hf.1) (lower_win hs hf') h4]
  exact base_cool Z I hs hκ hm hz hx hc (Nat.cast_nonneg j) hβ hf' h3

variable (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)

/-- Spectral 6797–6799. The raised top equals the old top joined
with the new floor by lower_top. Order zero is included. -/
theorem raise_floor {a t : ℝ} (hat : a ≤ t)
    (hκ : 0 < κ) (hm : L < m) (hn : 1 ≤ n) (hL : 0 < L) (hl : j+n-1 ≤ L)
    (hb : IsBand b) (hf : Admissible b (top v.resPrime n L m) f) :
    arithmetic Z I ι σ a j L m f ⊔ Probe.tap (up t) =
      arithmetic Z I ι σ t j L m (lowered (t-a) f) := by
  have h := ae_lower Z I (branchOf (v := v) ι σ) (sub_nonneg.mpr hat) hκ hm hn hL hl hb hf
  rw [arithmetic,arithmetic,base_shift,base_shift,← h,Probe.shift_sup,
    Probe.shift_shift,Probe.shift_tap,zero_add,← up_neg,← up_add,neg_sub,sub_add_cancel]

end
end Erdos366.Raise
