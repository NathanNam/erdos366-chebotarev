import FieldRoots
import Erdos366Gap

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

/-- Conditions visible at one complex embedding. No Galois or
auxiliary splitting-field hypothesis enters this definition. -/
structure Realizes (a b : ℕ) (e : F →ₐ[ℚ] ℂ) (Z : F) (U : Idx → F) : Prop where
  zeta : Z^2+Z+1=0
  poly : ∀ z : ℂ, Read366.evalInt z (coverPoly (orient a b)) = ∏ i, (z-e (U i))
  nonreal : ∀ i, notReal (e Z) (e (U i))
  average : (∑ i, Real.log (archSq (e Z) (e (U i)))) / 24 = Profile366.arch a b

theorem realizes_of_lifts (hr : RootList a b R)
    (hl : Lifts (orient a b) M R e Z U) : Realizes a b e Z U := by
  exact ⟨lifts_zeta hl,fun z => by simp only [hl.2.2,hr.poly],lifts_nonreal hr hl,
    by simp only [hl.2.1,hl.2.2,hr.average]⟩

theorem Realizes.nr (h : Realizes a b e Z U) (i : Idx) :
    Nonrational (lhsMark U i) (rhsMark Z U i) :=
  nonrational (e:=e) (by simpa [Nonreal,notReal,lhsMark,rhsMark] using h.nonreal i)

theorem Realizes.root (h : Realizes a b e Z U) (i : Idx) :
    FullPoly ((orient a b : ℤ):F) (U i) = 0 := by
  have hi := h.poly (e (U i))
  rw [evalCover,prod_eq_zero (mem_univ i) (sub_self _)] at hi
  apply e.injective
  simpa [FullPoly,map_ofNat] using hi

theorem Realizes.pred (h : Realizes a (a-1) e Z U) (i : Idx) :
    FullPoly ((-(a:ℤ):ℤ):F) (U i) = 0 := by
  have hh := h.root i
  rwa [show orient a (a-1) = -(a:ℤ) from ite_eq_right (by omega)] at hh

theorem Realizes.outside (h : Realizes a b e Z U) (ap : 0 < a) (bp : 0 < b)
    (adj : a+1=b ∨ b+1=a) : ∀ i, Off (support a b) (lhsMark U i) (rhsMark Z U i) := by
  have hout (p : Nat.Primes) (hp : p ∉ support a b) : Outside Idx (coverPoly (orient a b)) p := by
    have hx : p.val ∉ primes a b := fun hh => hp (mem_subtype.mpr hh)
    simp only [primes,mem_insert,mem_union,not_or] at hx
    have pp := p.prop.two_le
    have z {r : ℕ} (hr : 0<r) (hf : p.val ∉ r.primeFactors) : r.factorization p.val=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hh => hf (Nat.mem_primeFactors.mpr ⟨p.prop,hh,hr.ne'⟩))
    obtain ⟨h1,h2'⟩ := orientation p ap bp adj
    rw [z ap hx.2.2.1,Nat.cast_zero] at h1
    rw [z bp hx.2.2.2,Nat.cast_zero] at h2'
    exact unweighted (by omega) h1 h2' rfl
  have ho (i : Idx) : Off (support a b) (lhsMark U i) (rhsMark Z U i) :=
    fun p hp v => off_list e _ U h.poly Z h.zeta p v (hout p hp) i
  exact ho

theorem Realizes.best (h : Realizes a b e Z U) (ap : 0 < a) (bp : 0 < b)
    (adj : a+1=b ∨ b+1=a) : ∃ V, Best (support a b) Z U V := by
  choose W hw using fun i => top_exists (h.nr i) (h.outside ap bp adj i)
  exact ⟨W,hw⟩

theorem gap_iff_safe : GapBound a (a-1) δ ↔ Safe a δ := Iff.rfl
#check Realizes.best
#check gap_iff_safe

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms realizes_of_lifts
#print axioms Realizes.nr
#print axioms Realizes.root
#print axioms Realizes.pred
#print axioms Realizes.outside
#print axioms Realizes.best
#print axioms gap_iff_safe
