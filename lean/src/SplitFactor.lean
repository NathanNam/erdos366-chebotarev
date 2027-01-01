import OcticGlobal

namespace Split366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1300

def face (u A t : Qbar) :=
  t^4 + (24*u-6)*t^2 - 27 - 4*A*t*((2*u+1)*t^2-9)

theorem both {u Y A : Qbar} (hy : Y^2 = 1-u^3) (ha : A^2 = 1-u) (t : Qbar) :
    F Y t * F (-Y) t = face u A t * face u (-A) t := by
  unfold F face
  linear_combination (-64*t^6)*hy + (16*t^2*((2*u+1)*t^2-9)^2)*ha

theorem separate {u A t : Qbar} (hu : u ≠ 0) (ha : A ≠ 0) (ht : t ≠ 0)
    (hp : face u A t = 0) (hm : face u (-A) t = 0) : False := by
  unfold face at hp hm
  have h : (2*u+1)*t^2-9 = 0 := by
    apply (mul_eq_zero.mp (show 8*A*t*((2*u+1)*t^2-9) = 0 by linear_combination hm-hp)).resolve_left
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) ht
  have he : 324*u^2 = 0 := by
    linear_combination ((2*u+1)^2/2)*hp + ((2*u+1)^2/2)*hm -
      ((2*u+1)*t^2+9+(2*u+1)*(24*u-6))*h
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)) he

theorem face_map (σ : Qbar →+* Qbar) (u : ℕ) (A t : Qbar) :
    σ (face u A t) = face u (σ A) (σ t) := by
  simp [face,map_ofNat]

theorem root_action (ω : Qbar) (hω : hex.Root ω) (σ : Qbar →+* Qbar)
    (h : σ ω ≠ ω) : σ (2*ω+1) = -(2*ω+1) := by
  have hw : ω^2+ω+1=0 := by simpa [Root,Shape.e] using hω
  have hz : (σ ω)^2+σ ω+1=0 := by simpa using congrArg σ hw
  have e : σ ω+ω+1=0 := by
    apply (mul_eq_zero.mp (show (σ ω-ω)*(σ ω+ω+1)=0 by linear_combination hz-hw)).resolve_left
    exact sub_ne_zero.mpr h
  rw [map_add,map_one,map_mul,map_ofNat]
  linear_combination 2*e

end
end Split366
#print axioms Split366.both
#print axioms Split366.separate
#print axioms Split366.face_map
#print axioms Split366.root_action
