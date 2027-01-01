import AQ76Reduce

namespace Erdos366.CascadeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {ι G : Type} [AddCommGroup G] [Finite G]
variable (F : Law ι) (φ : Vec ι →+ G)

omit [Finite G] in
theorem invariant {x x' y y' : Vec ι}
    (u : cast ι G x = cast ι G x') (v : cast ι G y = cast ι G y') :
    φ (F x y) = φ (F x' y') := by
  exact (through (φ.comp (F.flip y)) u).trans (through (φ.comp (F x')) v)

/-- Descend the biadditive operation, followed by an arbitrary additive
image, through reduction modulo the order of the target on both inputs. -/
def factor : Small ι G →+ Small ι G →+ G :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => φ (F (lift x) (lift y))) (by
      intro y z
      have h : cast ι G (lift (y+z)) = cast ι G (lift y + lift z) := by
        rw [map_add,lift_cast,lift_cast,lift_cast]
      rw [invariant F φ (x := lift x) (x' := lift x) rfl h,map_add,map_add]))
    (by
      intro x y
      apply AddMonoidHom.ext
      intro z
      change φ (F (lift (x+y)) (lift z)) = φ (F (lift x) (lift z)) + φ (F (lift y) (lift z))
      have h : cast ι G (lift (x+y)) = cast ι G (lift x + lift y) := by
        rw [map_add,lift_cast,lift_cast,lift_cast]
      rw [invariant F φ h (y := lift z) (y' := lift z) rfl,map_add,
        AddMonoidHom.add_apply,map_add])

theorem factor_cast (x y : Vec ι) :
    factor F φ (cast ι G x) (cast ι G y) = φ (F x y) :=
  invariant F φ (lift_cast (cast ι G x)) (lift_cast (cast ι G y))

end
end Erdos366.CascadeGate
