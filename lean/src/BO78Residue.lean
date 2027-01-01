import BO78Root

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Polynomial IsLocalRing Erdos366.AgreeGate
open scoped Classical
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {b : ℕ} {π : R}

/-- Take the lift in the base, with zero lifted to zero. -/
def chooseRep (x : ResidueField R) : R :=
  if x = 0 then 0 else Classical.choose (residue_surjective x)

theorem chooseRep_zero : chooseRep (R := R) 0 = 0 := by simp [chooseRep]

theorem chooseRep_spec (x : ResidueField R) : residue R (chooseRep x) = x := by
  by_cases h : x = 0
  · rw [h,chooseRep_zero,map_zero]
  rw [chooseRep,ite_eq_right h]
  exact Classical.choose_spec (residue_surjective x)

theorem onto_red (h : 0 < b) (hp : Irreducible π) :
    Function.Surjective (red h hp) :=
  fun x => ⟨base b π (chooseRep x), (red_base h hp _).trans (chooseRep_spec x)⟩

def place (h : 0 < b) (hp : Irreducible π) : PlaceData (ResidueField R) where
  O := Extension b π
  domain := domain h hp
  t := root b π
  nz := root_ne h hp
  res := red h hp
  rep := fun x => base b π (chooseRep x)
  sectionLaw := fun x => (red_base h hp _).trans (chooseRep_spec x)
  ker := red_kernel h hp

theorem root_ideal (h : 0 < b) (hp : Irreducible π) :
    RingHom.ker (red h hp) = Ideal.span {root b π} := by
  ext x
  rw [RingHom.mem_ker,red_kernel,Ideal.mem_span_singleton]

end
end Erdos366.RingGate
