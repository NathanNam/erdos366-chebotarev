import AP76End
import AP76Gate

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

abbrev Vec (ι : Type) := ι → ℤ
abbrev Law (ι : Type) := Vec ι →+ Vec ι →+ Vec ι
abbrev Small (ι G : Type) := ι → ZMod (Nat.card G)

def cast (ι G : Type) : Vec ι →+ Small ι G :=
  AddMonoidHom.mk' (fun x j => (x j : ZMod (Nat.card G))) (by
    intro x y
    funext j
    simp)

def lift {ι G : Type} (x : Small ι G) : Vec ι := fun j => (x j).val

variable {ι G : Type} [AddCommGroup G] [Finite G]

theorem lift_cast (x : Small ι G) : cast ι G (lift x) = x := by
  let _ : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  funext j
  change (((x j).val : ℤ) : ZMod (Nat.card G)) = x j
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

omit [AddCommGroup G] [Finite G] in
theorem kernel {x : Vec ι} (h : cast ι G x = 0) : ∃ v : Vec ι, x = Nat.card G • v := by
  have hd : ∀ j, (Nat.card G : ℤ) ∣ x j := by
    intro j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    exact congrFun h j
  choose v hv using hd
  refine ⟨v,?_⟩
  funext j
  rw [Pi.smul_apply,nsmul_eq_mul,hv]

omit [Finite G] in
/-- Equal residues have identical images under *any* additive map to G. -/
theorem through (φ : Vec ι →+ G) {x y : Vec ι} (e : cast ι G x = cast ι G y) :
    φ x = φ y := by
  obtain ⟨v,h⟩ := kernel (G := G) (x := x-y) (by rw [map_sub,e,sub_self])
  apply sub_eq_zero.mp
  rw [← map_sub,h,map_nsmul]
  exact card_nsmul_eq_zero'

end
end Erdos366.CascadeGate
