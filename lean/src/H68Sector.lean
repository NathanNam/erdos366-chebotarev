import H68Restrict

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
variable {S : Sector}

theorem base_sector (h : S ≤ I) (hκ : 0 < κ) (hm : L < m) (hn : 1 ≤ n) (hL : 0 < L) (hl : j+n-1 ≤ L)
    (hb : IsBand b) (hf : Admissible b (top v.resPrime n L m) f) :
    (baseJet Z I L m (monomial v.resPrime τ j) f).res S =
      baseJet Z S L m (monomial v.resPrime τ j) f := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  obtain ⟨z,β,hz,hx,htop,hc,hβ⟩ := top_pair (m := m) τ hn hl
  have he := hf.2.2
  rw [← htop] at he
  obtain ⟨f',hf',h1,h2⟩ := clipped hb hx.le hf.1 hf.2.1 he
  have h3 : ∀ t, 0 < t → t * f' t ≤ nu v.resPrime z := fun t ht =>
    (mul_le_mul_of_nonneg_left (h1 t ht) ht.le).trans (level_energy b hx.le t ht)
  have fit := fits_energy Z hκ hm ⟨hx.le,hc⟩ hf' h3
  rw [base_ae Z I _ _ _ hκ hf.1 hf' h2,base_ae Z S _ _ _ hκ hf.1 hf' h2,
    base_read I _ fit,base_read S _ fit]
  unfold Rho.read
  rw [scalar_formula Z I hκ hm hz hx hc (Nat.cast_nonneg j) hβ hf' h3 fit,
      scalar_formula Z S hκ hm hz hx hc (Nat.cast_nonneg j) hβ hf' h3 fit]
  unfold Coeff.star
  rw [BProbe.raw_pull,BProbe.raw_pull,BProbe.raw_pull,BProbe.raw_pull,
    Probe.res_pull _ _ _ h,Probe.res_pull _ _ _ h]
  rw [pack,pack,restrict_multi Z I E h _ _ (restrict_master Z I h fit)]

theorem restrict_sector (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E) (a : ℝ)
    (h : S ≤ I) (hκ : 0 < κ) (hm : L < m) (hn : 1 ≤ n) (hL : 0 < L) (hl : j+n-1 ≤ L)
    (hb : IsBand b) (hf : Admissible b (top v.resPrime n L m) f) :
    (arithmetic Z I ι σ a j L m f).res S = arithmetic Z S ι σ a j L m f := by
  rw [arithmetic,arithmetic,base_shift,base_shift,Probe.res_shift _ _ h,
    base_sector Z I _ h hκ hm hn hL hl hb hf]

end
end Erdos366.Raise
