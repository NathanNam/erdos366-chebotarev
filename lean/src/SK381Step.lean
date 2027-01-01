import SK337End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset
variable {A : Type} [CommRing A]

def normal381 (r t : Aˣ) (a : A) : A := ↑((r*t)⁻¹) * a

theorem cancel381 (r t : Aˣ) (a : A) :
    (r:A) * (t:A) * normal381 r t a = a := by
  rw [normal381,← mul_assoc,← Units.val_mul,Units.mul_inv,one_mul]

theorem coord381 (n : ℕ) (D c p q z a e y h : A) (r t : Aˣ) (s : A)
    (hstep : p = normal381 r t (e*s)) :
    (1-D)*p*q ∣ (r:A)*(↑t * adjust335 n D c (p*q*z) (p*y+normal381 r t a) h) -
      (a+e*(s*y)) := by
  have hp : (r:A)*↑t*p = e*s := by rw [hstep,cancel381]
  have hh : (r:A)*↑t*(p*y+normal381 r t a) = a+e*(s*y) := by
    rw [mul_add,← mul_assoc _ p,hp,cancel381]
    ring
  rw [← hh,← mul_assoc,← mul_sub]
  exact dvd_mul_of_dvd_right (pair335 n D c p q z (p*y+normal381 r t a) h) _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.normal381
#print axioms Erdos366.Skeleton.Neutral.cancel381
#print axioms Erdos366.Skeleton.Neutral.coord381
