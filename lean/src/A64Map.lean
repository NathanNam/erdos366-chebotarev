import A64Lift
import C64Shift
import OAI.NumberTheory.Beal.Jets.WittGerm
import OAI.NumberTheory.Beal.Jets.Place

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 190000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open Erdos366.Columns NumberField

def intoGerm : OC v.resPrime →+* GermRing Z.U.toFilter Z.R where
  toFun x := GermRing.mk _ (Z.sec x)
  map_one' := by
    rw [← map_one (GermRing.mk (X := Z.R) Z.U.toFilter),GermRing.eq]
    exact Eventually.of_forall Z.sec_one
  map_zero' := by
    rw [GermRing.eq_zero]
    exact Eventually.of_forall Z.sec_zero
  map_add' x y := by
    rw [← map_add,GermRing.eq]
    exact Z.sec_add x.property y.property
  map_mul' x y := by
    rw [← map_mul,GermRing.eq]
    exact Z.sec_mul x.property y.property

abbrev reduced (j : Z.ι) := Red p (Z.R j)

def residue : OC v.resPrime →+* GermRing Z.U.toFilter (reduced Z) :=
  (GermRing.map (fun _ => Red.mk p)).comp (intoGerm Z)

theorem reduced_p : (p : GermRing Z.U.toFilter (reduced Z)) = 0 :=
  GermRing.cast_zero (fun _ => Red.cast_self)

def ordinary (n m : ℕ) : (prism v.resPrime).A →+* GermRing Z.U.toFilter (T Z n) :=
  GermRing.witt.comp (lifted v.resPrime (residue Z) (reduced_p Z) m)

theorem on_bracket (n m : ℕ) (a : Tilt v.resPrime) :
    ordinary Z n m (L62.bracket _ a) = GermRing.mk _ (coeff Z n m a) := by
  have he : residue Z ((iterateFrobeniusEquiv (Tilt v.resPrime) v.resPrime m).symm a).untilt =
      GermRing.mk _ (fun j => Red.mk p (Z.sec (sharp v.resPrime m a) j)) :=
    GermRing.map_mk _ _
  rw [ordinary,RingHom.comp_apply,lifted_bracket,he,GermRing.witt_teich]
  rfl

end
end Erdos366.Action
