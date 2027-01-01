import T68LocalApprox

namespace Erdos366.Tile
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Set Filter NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open OAI.NumberTheory.Transcendence.Arith WithZero
open scoped Topology


variable {R S : Type} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
variable (f : R →+* S) (h : ∀ x : R, f x ∈ J ↔ x ∈ I)
variable (hs : ∀ y : S, ∃ x : R, f x - y ∈ J)

def residueMap : (R ⧸ I) →+* (S ⧸ J) :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp f)
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr ((h x).mpr hx))

theorem residueMap_mk (x : R) :
    residueMap I J f h (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J (f x) := rfl

include hs in
theorem residue_bijective : Function.Bijective (residueMap I J f h) := by
  constructor
  · intro x y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [residueMap_mk,residueMap_mk,Ideal.Quotient.eq,Ideal.Quotient.eq,← map_sub,h]
    exact id
  · intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a,ha⟩ := hs x
    exact ⟨Ideal.Quotient.mk _ a,Ideal.Quotient.eq.mpr ha⟩

def residueEquiv : (R ⧸ I) ≃+* (S ⧸ J) :=
  RingEquiv.ofBijective _ (residue_bijective I J f h hs)

end
end Erdos366.Tile
