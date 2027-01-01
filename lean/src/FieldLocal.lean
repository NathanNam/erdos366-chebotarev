import FieldMotion
import FieldOct
import FieldRoots

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [NumberField F] {a b M : ℕ} {R : Idx → ℂ}
  {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ} {V : Idx → Family F}
  {x y : F} {A : ℤ} {p : Nat.Primes} {δ : ℝ}

def rowValue (p : Nat.Primes) (z u : ℂ_[p]) : ℝ :=
  peakLocal p (1-u) (z-z^2*u)

def primeValue (A : ℤ) (p : Nat.Primes) :=
  (∑ j, rowValue p (fixedZ ℂ_[p]) (octCube (octRoots ℂ_[p] A j))) / 8

theorem prime_eq {z : ℂ_[p]} (hz : z^2+z+1=0) {L : Idx → ℂ_[p]}
    (hL : ∀ t, Read366.evalInt t (coverPoly A) = ∏ i, (t-L i)) :
    (∑ i, rowValue p z (L i))/24 = primeValue A p := by
  have hs : ∀ i, rowValue p z (L i) = rowValue p (fixedZ ℂ_[p]) (L i) :=
    fun _ => peakLocal_motion hz (fixedZ_spec hz) rfl
  simp_rw [hs]
  exact oct_reduce hL _ (fun u v hc =>
    peakLocal_motion (fixedZ_spec hz) (fixedZ_spec hz) hc)

theorem oct_independent {z : ℂ_[p]} (hz : z^2+z+1=0)
    {L V : Fin 8 → ℂ_[p]}
    (hL : ∀ t, Read366.evalInt t (Orbit93.P (-A-1)) = ∏ i, (t-L i))
    (hv : ∀ i, (V i)^3=L i) :
    (∑ i, rowValue p z (V i))/8 = primeValue A p := by
  obtain ⟨U,hU,hs⟩ := oct_lift_list hL
  have h := hs (rowValue p z) (fun _ _ h => peakLocal_motion hz hz h)
  have hh : ∀ i, rowValue p z (V i) = rowValue p z (octCube (L i)) :=
    fun i => peakLocal_motion hz hz ((hv i).trans (octCube_spec _).symm)
  simp_rw [hh]
  linarith only [h,prime_eq hz hU]

def adjusted (x y : F) (p : Nat.Primes) (v : PPlace F p.val) :=
  localTop x y p v - Profile366.mass * logSize p v x y

theorem adjusted_eq (p : Nat.Primes) (v : PPlace F p.val) (x y : F) :
    adjusted x y p v = peakLocal p (atPlace p v x) (atPlace p v y) := by
  rw [peakLocal,norm_atPlace,norm_atPlace]
  rfl

/-- Every place over p has the identical 24-row average before applying its weight. -/
theorem place_eq (hz : Z^2+Z+1=0)
    (he : ∀ t : ℂ, Read366.evalInt t (coverPoly A) = ∏ i, (t-e (U i)))
    (p : Nat.Primes) (v : PPlace F p.val) :
    (∑ i, adjusted (lhsMark U i) (rhsMark Z U i) p v) / 24 = primeValue A p := by
  have hζ : (atPlace p v Z)^2+atPlace p v Z+1=0 := by simpa using congrArg (atPlace p v) hz
  have hl : ∀ t : ℂ_[p], Read366.evalInt t (coverPoly A) = ∏ i, (t-atPlace p v (U i)) :=
    list_map e he (atPlace p v).toRingHom
  simp only [lhsMark,rhsMark,adjusted_eq,map_sub,map_one,map_mul,map_pow]
  exact prime_eq hζ hl

#check prime_eq
#check place_eq

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms rowValue
#print axioms primeValue
#print axioms prime_eq
#print axioms oct_independent
#print axioms adjusted
#print axioms adjusted_eq
#print axioms place_eq
