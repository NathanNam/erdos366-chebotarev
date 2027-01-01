import CE76Final
namespace Erdos366.DualGate
open Erdos366.OmitGate
open Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.RawPacket Erdos366.LeafScale Erdos366.ShadowAngles Erdos366.ShadowGate
open Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.FiniteShadow Erdos366.MomentProof
open Erdos366.BillGate
set_option maxRecDepth 7000
variable {R A ι : Type} [Ring R] [AddCommGroup A]

/-- All endomorphisms are additive. Their multiplication is composition. -/
abbrev Panel (R A : Type) [Ring R] [AddCommGroup A] := AddMonoid.End (R →+ A)

def act (R A : Type) [Ring R] [AddCommGroup A] : R →+* Panel R A where
  toFun x := AddMonoidHom.mk' (fun f : R →+ A =>
    AddMonoidHom.mk' (fun t => f (t*x)) (by
      intro t u
      rw [add_mul,map_add])) (by
        intro f g
        apply AddMonoidHom.ext
        intro t
        rfl)
  map_one' := by
    apply AddMonoidHom.ext
    intro f
    apply AddMonoidHom.ext
    intro t
    exact congrArg f (mul_one t)
  map_mul' x y := by
    apply AddMonoidHom.ext
    intro f
    apply AddMonoidHom.ext
    intro t
    exact congrArg f (mul_assoc t x y).symm
  map_zero' := by
    apply AddMonoidHom.ext
    intro f
    apply AddMonoidHom.ext
    intro t
    change f (t * 0) = 0
    rw [mul_zero,map_zero]
  map_add' x y := by
    apply AddMonoidHom.ext
    intro f
    apply AddMonoidHom.ext
    intro t
    change f (t*(x+y)) = f (t*x) + f (t*y)
    rw [mul_add,map_add]

def readAt (f : R →+ A) : Panel R A →+ A :=
  AddMonoidHom.mk' (fun U => U f 1) (by intros; rfl)

theorem read_act (f : R →+ A) (x : R) : readAt f (act R A x) = f x :=
  congrArg f (one_mul x)

theorem panel_finite [Finite A] [Fintype ι] [DecidableEq ι]
    (basis : Vec ι ≃+ R) : Finite (Panel R A) := by
  have coord (v : Vec ι) : v = ∑ i, v i • (Pi.single i (1:ℤ) : Vec ι) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  let f := fun g : R →+ A => fun i => g (basis (Pi.single i 1))
  have inj : Function.Injective f := by
    intro g h eq
    apply AddMonoidHom.ext
    intro x
    obtain ⟨v,rfl⟩ := basis.surjective x
    rw [coord v,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,map_zsmul,map_zsmul]
    exact congrArg (v i • ·) (congrFun eq i)
  let _ : Finite (R →+ A) := Finite.of_injective f inj
  exact Finite.of_injective (fun U : Panel R A => ⇑U)
    (fun _ _ e => AddMonoidHom.ext (congrFun e))

end
end Erdos366.DualGate
