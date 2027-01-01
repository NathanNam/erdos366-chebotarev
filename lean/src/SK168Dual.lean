import SK168Action
import Lift93
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Read366 TrivSqZeroExt
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5600
variable {p : Nat.Primes} {F : Fontaine p}
open Lift93
variable (A : LiftAction F) (j : ℕ)

theorem LiftAction.xi_dvd : F.ξ j ∣ A.e (F.ξ j) := by
  apply F.dvd_of_atShift
  rw [A.shift,F.atShift_ξ,map_zero]

theorem LiftAction.xi_assoc : Associated (F.ξ j) (A.e (F.ξ j)) := by
  apply associated_of_dvd_dvd (A.xi_dvd j)
  have h := map_dvd A.e (A.inv.xi_dvd j)
  change A.e (F.ξ j) ∣ A.e (A.e.symm (F.ξ j)) at h
  rwa [A.e.apply_symm_apply] at h

theorem LiftAction.punit :
    IsUnit (((shifted F j).comp A.e.toRingHom) (p.val : F.A)) := by
  rw [map_natCast,← map_natCast (shifted F j)]
  exact shifted_p F j

def LiftAction.aux : B F →+* DualNumber ℂ_[p] :=
  IsLocalization.Away.lift (p.val : F.A) (A.punit j)

theorem LiftAction.aux_incl (x : F.A) :
    A.aux j (Lift93.incl F x) = shifted F j (A.e x) :=
  IsLocalization.Away.lift_eq _ _ _

theorem LiftAction.vanish {x : B F} (h : x ∈ Ideal.span {Lift93.incl F (F.ξ j) ^ 2}) :
    A.aux j x = 0 := by
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp h
  have hv : A.aux j (Lift93.incl F (F.ξ j) ^ 2) = 0 := by
    rw [map_pow,A.aux_incl,← map_pow,shifted_zero]
    exact pow_dvd_pow_of_dvd (A.xi_dvd j) 2
  rw [hb,map_mul,hv,zero_mul]

/-- Pass the action through the square of the kernel before comparing
the values of the two coefficients. -/
def LiftAction.onDual : DualNumber ℂ_[p] →+* DualNumber ℂ_[p] :=
  (Ideal.Quotient.lift (Ideal.span {Lift93.incl F (F.ξ j) ^ 2}) (A.aux j)
    (fun _ h => A.vanish j h)).comp (iso F j).symm.toRingHom

theorem LiftAction.on_loc (x : B F) : A.onDual j (loc F j x) = A.aux j x := by
  rw [← iso_reduce, LiftAction.onDual,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom,RingEquiv.symm_apply_apply]
  rfl

theorem LiftAction.on_shifted (x : F.A) :
    A.onDual j (F.dual (F.frob j x)) = F.dual (F.frob j (A.e x)) := by
  change A.onDual j (shifted F j x) = shifted F j (A.e x)
  rw [← loc_incl,A.on_loc,A.aux_incl]

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.LiftAction.xi_dvd
#print axioms Global366.SlotEnergy.LiftAction.xi_assoc
#print axioms Global366.SlotEnergy.LiftAction.punit
#print axioms Global366.SlotEnergy.LiftAction.aux
#print axioms Global366.SlotEnergy.LiftAction.aux_incl
#print axioms Global366.SlotEnergy.LiftAction.vanish
#print axioms Global366.SlotEnergy.LiftAction.onDual
#print axioms Global366.SlotEnergy.LiftAction.on_loc
#print axioms Global366.SlotEnergy.LiftAction.on_shifted
