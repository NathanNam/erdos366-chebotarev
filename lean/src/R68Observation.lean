import R68Rules
import R68Partition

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

def baseJet (Z : ScaledModel v κ) (I : Sector) (n m : ℕ)
    (α : (prism v.resPrime).R E) (f : ℝ → ℝ) :=
  ((unshifted Z E n m I f).transfer ((action Z E n m).act α) (Probe.tap 0)).pull 0
    (overLit Z E n)

def literalJet (Z : ScaledModel v κ) (I : Sector) (n m : ℕ)
    (α : (prism v.resPrime).R E) (a : Plane) (f : ℝ → ℝ) :=
  (((unshifted Z E n m I f).shift a).transfer ((action Z E n m).act α)
    (Probe.tap a)).pull a (overLit Z E n)

theorem base_shift (Z : ScaledModel v κ) (I : Sector) (n m : ℕ)
    (α : (prism v.resPrime).R E) (a : Plane) (f : ℝ → ℝ) :
    literalJet Z I n m α a f = (baseJet Z I n m α f).shift a := by
  rw [literalJet,baseJet,← shift_transfer,pull_shift_zero]

theorem base_read (I : Sector) (α : (prism v.resPrime).R E)
    (h : Fits Z n (zoomed v.resPrime κ m f)) :
    baseJet Z I n m α f = (read I α h).raw := rfl

theorem base_ae (Z : ScaledModel v κ) (I : Sector) (n m : ℕ)
    (α : (prism v.resPrime).R E) (hκ : 0 < κ)
    (hf : Window 0 f) (hg : Window 0 g) (he : f =ᵐ[logHaar] g) :
    baseJet Z I n m α f = baseJet Z I n m α g := by
  rw [baseJet,baseJet,unshifted_ae Z E n m I hκ hf hg he]

theorem base_join (Z : ScaledModel v κ) (I : Sector) (hκ : 0 < κ) (hm : l+1 < m)
    (hu : u ≠ 0) (hx : 0 < nu v.resPrime u)
    (hc : nu v.resPrime u ≤ ceiling v.resPrime (l+1) m)
    (hr : 0 ≤ r) (hd : Dual v.resPrime (l+1) α β r (nu v.resPrime u))
    (hf : Window 0 f) (hg : Window 0 g)
    (e : ∀ z, 0 < z → z * f z ≤ nu v.resPrime u)
    (e' : ∀ z, 0 < z → z * g z ≤ nu v.resPrime u) :
    baseJet Z I (l+1) m α (f ⊔ g) =
      baseJet Z I (l+1) m α f ⊔ baseJet Z I (l+1) m α g := by
  have ha := fits_energy Z hκ hm ⟨hx.le,hc⟩ hf e
  have hb := fits_energy Z hκ hm ⟨hx.le,hc⟩ hg e'
  have hh := fits_energy (f := f ⊔ g) Z hκ hm ⟨hx.le,hc⟩ (hf.sup hg) (energy_join e e')
  rw [base_read I α hh,base_read I α ha,base_read I α hb,
    read_join Z I hκ hm hu hx hc hr hd hf hg e e' ha hb hh,BProbe.raw_sup]

end
end Erdos366.Rho
