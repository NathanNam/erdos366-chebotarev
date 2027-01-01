import M68Point
import M68Pack

namespace Erdos366.Gate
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

variable {I₁ I₂ O : Sector} {C : Cut} {s t : Set ℝ}
  {h : ℝ → ℝ} {a : ℝ} {j₁ j₂ : ℕ}

/-- Pointwise tests are required for some representatives of the given profiles.
The three witnesses can differ on null sets and need only be radial. -/
def Prices (I₁ I₂ O : Sector) (b : Set ℝ) (j₁ j₂ : ℕ) (f g h : ℝ → ℝ) : Prop :=
  ∃ f' g' h', Radial 0 f' ∧ Radial 0 g' ∧ Radial 0 h' ∧
    f =ᵐ[logHaar] f' ∧ g =ᵐ[logHaar] g' ∧ h =ᵐ[logHaar] h' ∧
    (0 < j₁ → Left I₁ I₂ O b f' h') ∧
    (0 < j₂ → Left I₂ I₁ O b g' h')

variable (Z) [IsGalois ℚ E] (G : Fontaine.Branch v.resPrime E)
local notation "slot" => monomial v.resPrime G

theorem pointwise (hf : Window 0 f) (hg : Window 0 g) (hh : Window 0 h)
    (he : ∀ u v, Shares I₁ I₂ O u v → ∀ r ∈ b,
      (0 < j₁ → r*h r ≤ (u*r)*f (u*r)) ∧ (0 < j₂ → r*h r ≤ (v*r)*g (v*r))) :
    Prices I₁ I₂ O b j₁ j₂ f g h :=
  ⟨f,g,h,hf.toRadial,hg.toRadial,hh.toRadial,EventuallyEq.rfl,EventuallyEq.rfl,
    EventuallyEq.rfl,fun hj u v hw r hr => (he u v hw r hr).1 hj,
    fun hk u v hw r hr => (he v u (shares_swap hw) r hr).2 hk⟩

theorem cropped_read (I : Sector) (j : ℕ) {s' : Set ℝ} {f' : ℝ → ℝ}
    (hκ : 0 < κ) (hf : Admissible s (top v.resPrime n L m) f)
    (hs : s ⊆ s') (he : f =ᵐ[logHaar] f')
    (hfit : Fits Z L (zoomed v.resPrime κ m (crop s' (top v.resPrime n L m) f'))) :
    baseJet Z I L m (slot j) f = (Rho.read I (slot j) hfit).raw := by
  have hp := div_pos (pow_pos (one_pos.trans (prime_gt v.resPrime)) m) hκ
  have hw : Window 0 (crop s' (top v.resPrime n L m) f') := by
    have hu := hfit.win.dilate (inv_pos.mpr hp)
    simpa only [zoomed, mul_inv_cancel_left₀ hp.ne'] using hu
  exact (base_ae Z I L m _ hκ hf.1 hw (crop_ae hf hs he (top_nonneg _ _ _ _))).trans
    (base_read I _ hfit)

/-- The product implication at the original precision, before common translation. -/
theorem base_products (hκ : 0 < κ) (hL : 0 < L) (hm : L < m)
    (hi : I₁ ≤ C.I) (hj : I₂ ≤ C.I) (hd : Between I₁ I₂ C.J)
    (hs : IsBand s) (ht : IsBand t) (hb : IsBand b)
    (hf : Admissible s (top v.resPrime n L m) f)
    (hg : Admissible t (top v.resPrime n L m) g)
    (hh : Admissible b (top v.resPrime n L m) h)
    (he : Prices I₁ I₂ C.J b j₁ j₂ f g h) :
    ∀ (Ω : World Z.series) (x y : Ω.Val (fun _ => ModO E (p^L))),
      Ω.Has (baseJet Z I₁ L m (slot j₁) f) x → Ω.Has (baseJet Z I₂ L m (slot j₂) g) y →
      Ω.Has ((baseJet Z C.J L m (slot (j₁+j₂)) h).focus C.I 0) (x*y) := by
  obtain ⟨f',g',h',hf',hg',hh',ef,eg,eh,he₁,he₂⟩ := he
  obtain ⟨B,hB⟩ := hb.upper
  obtain ⟨R,hR⟩ := hs.upper
  obtain ⟨S,hS⟩ := ht.upper
  let B' := max B (max R S)
  have hu : b ⊆ Iic B' := hB.trans (Iic_subset_Iic.mpr (le_max_left ..))
  have hv : s ⊆ Iic B' := hR.trans (Iic_subset_Iic.mpr
    ((le_max_left ..).trans (le_max_right ..)))
  have hw : t ⊆ Iic B' := hS.trans (Iic_subset_Iic.mpr
    ((le_max_right ..).trans (le_max_right ..)))
  have F₁ := crop_fits Z hκ hL hm measurableSet_Iic (Subset.refl (Iic B')) hf' n
  have F₂ := crop_fits Z hκ hL hm measurableSet_Iic (Subset.refl (Iic B')) hg' n
  have F₃ := crop_fits Z hκ hL hm hb.measurable hu hh' n
  intro Ω x y
  rw [cropped_read Z G _ _ hκ hf hv ef F₁,cropped_read Z G _ _ hκ hg hw eg F₂,
    cropped_read Z G _ _ hκ hh (Subset.refl b) eh F₃]
  exact on_literal Z G hκ F₁ F₂ F₃ hi hj
    (fun hj => crop_energy hd hf' hu (top_nonneg _ _ _ _) (he₁ hj))
    (fun hj => (crop_energy (between_swap hd) hg' hu (top_nonneg _ _ _ _) (he₂ hj)).swap)

end
end Erdos366.Gate
