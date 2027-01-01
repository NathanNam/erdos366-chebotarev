import BM78System

namespace Erdos366.AgreeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

/-- The local properties used in the comparison. No homomorphism law is
required of the choice of representatives. -/
structure PlaceData (F : Type) [Field F] where
  O : Type
  [ring : CommRing O]
  [domain : IsDomain O]
  t : O
  nz : t ≠ 0
  res : O →+* F
  rep : F → O
  sectionLaw : ∀ x, res (rep x) = x
  ker : ∀ x, res x = 0 ↔ t ∣ x

attribute [instance] PlaceData.ring PlaceData.domain
variable {F : Type} [Field F] (P : PlaceData F)

def powerIdeal (n : ℕ) := Ideal.span ({P.t ^ n} : Set P.O)
abbrev Cut (n : ℕ) := P.O ⧸ powerIdeal P n
def reduceAt (n : ℕ) : P.O →+* Cut P n := Ideal.Quotient.mk _

theorem reduces {n : ℕ} (x y : P.O) :
    reduceAt P n x = reduceAt P n y ↔ P.t ^ n ∣ x - y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

def uniform (j : ℕ) := reduceAt P (j+1) P.t

def residue (j : ℕ) : Cut P (j+1) →+* F :=
  Ideal.Quotient.lift _ P.res (by
    intro x hx
    exact (P.ker _).mpr (dvd_trans (dvd_pow_self P.t (Nat.succ_ne_zero j))
      (Ideal.mem_span_singleton.mp hx)))

theorem residue_rep (j : ℕ) (x : F) :
    residue P j (reduceAt P (j+1) (P.rep x)) = x := P.sectionLaw x

theorem sur (j : ℕ) : Function.Surjective (residue P j) :=
  fun x => ⟨_,residue_rep P j x⟩

theorem principal (j : ℕ) (x : Cut P (j+1)) :
    residue P j x = 0 ↔ uniform P j ∣ x := by
  constructor
  · obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    intro h
    exact map_dvd (reduceAt P (j+1)) ((P.ker y).mp h)
  · rintro ⟨y,rfl⟩
    have e : residue P j (uniform P j) = 0 := (P.ker P.t).mpr dvd_rfl
    rw [map_mul,e,zero_mul]

theorem last_power (j : ℕ) : uniform P j ^ j ≠ 0 := by
  have nt : ¬ IsUnit P.t := by
    intro h
    have a := h.map P.res
    exact a.ne_zero ((P.ker P.t).mpr dvd_rfl)
  unfold uniform
  rw [← map_pow]
  intro eq
  have v : P.t ^ (j+1) ∣ P.t ^ j :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp eq)
  exact (Nat.not_succ_le_self j) ((pow_dvd_pow_iff P.nz nt).mp v)

theorem vanishes (j : ℕ) : uniform P j ^ (j+1) = 0 := by
  unfold uniform
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)

end
end Erdos366.AgreeGate
