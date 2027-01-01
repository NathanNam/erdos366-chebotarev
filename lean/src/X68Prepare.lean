import X68Clip
import X68Master
import X68Pull

namespace Erdos366.Scale
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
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
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

variable (Z) (I : Sector) [IsGalois ℚ E] (G : Fontaine.Branch v.resPrime E)

/-- A single unshifted frame for the profile and all of its bracket shifts. -/
theorem prepared (hκ : 0 < κ) (hm : L < m) (hL : 0 < L) (hn : 1 ≤ n)
    (hl : j+n-1 ≤ L) (hb : IsBand b) (hf : Admissible b (top v.resPrime n L m) f) :
    ∃ P : BProbe Z.series I (fun i => Over E (T Z L i)), P.Stable ∧
      (action Z E L m).star (monomial v.resPrime G j) P = ⊥ ∧
      (P.pull (overLit Z E L)).raw = baseJet Z I L m (monomial v.resPrime G j) f ∧
      ∀ (w : Tilt v.resPrime) (d : ℕ), w ≠ 0 →
        (((action Z E L m).star ((cutoff v.resPrime ((prism v.resPrime).R E) w)^d) P).pull
          (overLit Z E L)).raw =
          baseJet Z I L m (monomial v.resPrime G j) (trim (d*nu v.resPrime w) f) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  obtain ⟨z,β,hz,hx,ht,hc,hβ⟩ := top_pair (m := m) G hn hl
  obtain ⟨k,hk,hk',heq⟩ := clipped hb (top_nonneg _ _ _ _) hf.1 hf.2.1 hf.2.2
  have he : ∀ r, 0 < r → r*k r ≤ nu v.resPrime z := fun r hr =>
    (mul_le_mul_of_nonneg_left (hk' _ hr) hr.le).trans
      ((level_energy b (top_nonneg _ _ _ _) _ hr).trans_eq ht.symm)
  have h := fits_energy Z hκ hm ⟨hx.le,hc⟩ hk he
  have hs := scalar_formula Z I hκ hm hz hx hc (Nat.cast_nonneg j) hβ hk he h
  refine ⟨(action Z E (l+1) m).ker (monomial v.resPrime G j) (pack E I h),?_,
    Coeff.kill_ker _ _ _,?_,?_⟩
  · rw [hs]
    exact Coeff.stable_star _ (stable_multi Z E _ (stable_one Z I h)) _
  · rw [base_ae Z I _ _ _ hκ hf.1 hk heq,base_read I _ h]
    rfl
  intro w d hw
  rw [← cut_pow,← grid_power]
  have hv := height_nonneg v.resPrime (w^d)
  have hk'' : Window 0 (trim (nu v.resPrime (w^d)) k) := hk.tilt hv
  have he' : ∀ r, 0 < r → r * trim (nu v.resPrime (w^d)) k r ≤ nu v.resPrime z :=
    fun r hr => (mul_le_mul_of_nonneg_left (trim_le hk hv hr) hr.le).trans (he r hr)
  have h' := fits_energy Z hκ hm ⟨hx.le,hc⟩ hk'' he'
  have hs' := scalar_formula Z I hκ hm hz hx hc (Nat.cast_nonneg j) hβ hk'' he' h'
  rw [hs,Coeff.star_swap,master_eq Z E hκ I (pow_ne_zero d hw) h h']
  erw [← hs',
    base_ae Z I _ _ _ hκ (hf.1.tilt hv) hk'' (trim_ae heq _),base_read I _ h']
  rfl

end
end Erdos366.Scale
