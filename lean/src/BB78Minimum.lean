import BB78Line


namespace Erdos366.GateHeat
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
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval
open Erdos366.GuardShift
open Erdos366.MatchCarry

variable {B J C I : Sector} {a b s t H : ℝ}

def orderedHeat (B J C : Sector) (a b : ℝ) :=
  if a ≤ b then blend B.hi J.lo C.hi a b else blend B.lo J.hi C.lo a b

def heat (B J C : Sector) (a b : ℝ) :=
  if B.hi < J.lo then orderedHeat B J C a b else orderedHeat C J B b a

def Certified (B J C : Sector) (a b H : ℝ) :=
  (∃ s t, Equilibrium B J C s t ∧ s*a+t*b = H) ∧ ∃ p, Support B J C a b H p

theorem certify_forward (g : Forward B J C) (a b : ℝ) :
    Certified B J C a b (orderedHeat B J C a b) := by
  unfold orderedHeat
  split
  next e =>
    exact ⟨⟨_,_,ratio_weights g (l := B.hi) (m := J.lo) (r := C.hi)
      ⟨B.lt.le,le_rfl⟩ ⟨le_rfl,J.lt.le⟩ ⟨C.lt.le,le_rfl⟩,rfl⟩,_,rising g e⟩
  next e =>
    exact ⟨⟨_,_,ratio_weights g (l := B.lo) (m := J.hi) (r := C.lo)
      ⟨le_rfl,B.lt.le⟩ ⟨J.lt.le,le_rfl⟩ ⟨le_rfl,C.lt.le⟩,rfl⟩,_,falling g (le_of_not_ge e)⟩

theorem certify (g : Between B J C) (a b : ℝ) : Certified B J C a b (heat B J C a b) := by
  rcases g with d|d
  · rw [heat, ite_eq_left d.1]
    exact certify_forward d a b
  · have u := J.lt.trans d.2
    rw [heat,ite_eq_right (not_lt.mpr (u.trans B.lt).le)]
    obtain ⟨⟨s,t,e,h⟩,p,v,w,k⟩ := certify_forward d b a
    exact ⟨⟨t,s,equilibrium_flip e,(add_comm ..).trans h⟩,p,w,v,k⟩

theorem heat_le (g : Between B J C) (a b : ℝ) (e : Equilibrium B J C s t) :
    heat B J C a b ≤ s*a + t*b := by
  obtain ⟨p,h⟩ := (certify g a b).2
  exact support_bound h e

theorem heat_min (g : Between B J C) (a b : ℝ) :
    IsLeast {z | ∃ s t, Equilibrium B J C s t ∧ s*a + t*b = z} (heat B J C a b) := by
  refine ⟨(certify g a b).1,?_⟩
  rintro _ ⟨s,t,e,rfl⟩
  exact heat_le g a b e

end
end Erdos366.GateHeat
