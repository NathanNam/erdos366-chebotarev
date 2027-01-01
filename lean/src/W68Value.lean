import W68Image

namespace Erdos366.First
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

variable (Z) (G : Fontaine.Branch v.resPrime E)
variable {φ : ∀ i, ModO E (v.resPrime.val^L) →+ Out Z L i}

def evalOut (L : ℕ) : (prism v.resPrime).R E →+* GermRing Z.U.toFilter (Out Z L) :=
  (projected Z L).comp ((slotEv (prism v.resPrime) 0 G).codRestrict _
    (slotEv_norm _ _ G))

theorem eval_apply (L : ℕ) (x : (prism v.resPrime).R E) :
    evalOut Z G L x =
      GermRing.mk _ (fun i => Red.mk _ (Z.sec (slotEv (prism v.resPrime) 0 G x) i)) :=
  projected_apply _ _ _

theorem on_digits (hm : L ≤ m+1) (x : (prism v.resPrime).A) :
    GermRing.map (X := T Z L) (Y := Out Z L) (fun _ => W.late hm)
      (Erdos366.Action.ordinary Z L m x) =
    evalOut Z G L (algebraMap _ ((prism v.resPrime).R E) x) := by
  let lhs := (GermRing.map (X := T Z L) (Y := Out Z L) (fun _ => W.late hm)).comp
    (Erdos366.Action.ordinary Z L m)
  let rhs := (evalOut Z G L).comp (algebraMap (prism v.resPrime).A ((prism v.resPrime).R E))
  refine DFunLike.congr_fun (digit_ext v.resPrime L ?_ lhs rhs ?_) x
  · rw [← Nat.cast_pow]
    exact GermRing.cast_zero (fun _ => Red.cast_self)
  intro z
  unfold lhs rhs
  have h0 : signedFrob (prism v.resPrime) 0 = (prism v.resPrime).frob 0 := by simp [signedFrob]
  rw [RingHom.comp_apply,RingHom.comp_apply,on_bracket,GermRing.map_mk,
      eval_apply,slotEv_incl,h0,powered_bracket,pow_zero,pow_one,theta_bracket,GermRing.eq]
  filter_upwards [Z.sec_pow (sharp_norm v.resPrime m z) (p^m)] with i hi
  rw [sharp_power] at hi
  rw [coeff,Columns.bracket,W.late_teich,hi]

end
end Erdos366.First
