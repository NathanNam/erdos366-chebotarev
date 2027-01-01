import Read78

namespace Erdos366.BatchGate
open NumberField OAI.NumberTheory.Transcendence.Arith Erdos366.RingGate
open Erdos366.AgreeGate Erdos366.CollisionGate
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E]

open Finset

def AboveAll (s : Finset (FinPlace E)) (q : ℕ) := ∀ v : FinPlace E, v.resPrime.val = q → v ∈ s

def Places (E : Type) [Field E] [NumberField E] (S : Finset ℕ) : Finset (FinPlace E) :=
  S.biUnion fun q => (FinPlace.finite_resPrime E q).toFinset

theorem mem_places (S : Finset ℕ) (v : FinPlace E) :
    v ∈ Places E S ↔ v.resPrime.val ∈ S := by
  simp [Places]

theorem total_degree (s : Finset (FinPlace E)) (q : ℕ) (hq : q.Prime)
    (h : AboveAll s q) :
    ∑ v ∈ s with v.resPrime.val = q, v.deg = Module.finrank ℤ (𝓞 E) := by
  let t := s.filter fun v => v.resPrime.val = q
  let P : Nat.Primes := ⟨q,hq⟩
  let f (v : Place E) := if v.base = some P then v.weight else 0
  have cover : Function.support f ⊆ ↑(t.image Place.fin) := by
    intro v hv
    have e : v.base = some P := by
      by_contra ne
      exact hv (ite_eq_right ne)
    cases v with
    | inf _ => cases e
    | fin w =>
      have m : w.resPrime.val = q := congrArg Subtype.val (Option.some.inj e)
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨h w m,m⟩,rfl⟩
  have one : (∑ v ∈ t, v.place.weight) = 1 := by
    have w : ∑ᶠ v, f v = 1 := Place.sum_weight_base E (some P)
    rw [finsum_eq_sum_of_support_subset _ cover,sum_image Place.fin_injective.injOn] at w
    refine Eq.trans (sum_congr rfl fun v hv => ?_) w
    exact (ite_eq_left (show (Place.fin v).base = some P from
      congrArg some (Subtype.ext (mem_filter.mp hv).2))).symm
  change (∑ v ∈ t, (v.deg : ℝ) / Module.finrank ℚ E) = 1 at one
  have pos : (0:ℝ) < Module.finrank ℚ E := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ E)
  rw [← sum_div, div_eq_iff pos.ne',one_mul] at one
  rw [RingOfIntegers.rank]
  exact_mod_cast one

/-- Unramified and residue degree one at every place above p. -/
def Split (E : Type) [Field E] [NumberField E] (p : ℕ) :=
  ∀ v : FinPlace E, v.resPrime.val = p → v.e = 1 ∧ v.f = 1

def fibre (s : Finset (FinPlace E)) (p : ℕ) := s.filter fun v => v.resPrime.val = p

theorem split_count (s : Finset (FinPlace E)) (p : ℕ) (hp : p.Prime)
    (h : AboveAll s p) (split : Split E p) :
    Fintype.card ↥(fibre s p) = Module.finrank ℤ (𝓞 E) := by
  rw [Fintype.card_coe,← total_degree s p hp h]
  refine (show (fibre s p).card = ∑ _v ∈ fibre s p, 1 by simp).trans ?_
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨a,b⟩ := split v (mem_filter.mp hv).2
  rw [FinPlace.deg,a,b,mul_one]

end
end Erdos366.BatchGate
