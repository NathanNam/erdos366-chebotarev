import B211Assemble

namespace Erdos366.Prices.LocalCost
open OAI.NumberTheory.Transcendence.Arith
open Erdos366.Prices.Laws
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Restrict the unpowered absolute value, at any price scale. -/
theorem induced_place {K A : Type} [Field K] [NumberField K] [Field A] [CharZero A]
    {u : FinPlace ℚ} {t : ℝ} (q : LocalPair A u t) (i : K →+* A) :
    ∃ w : FinPlace K, w.resPrime = u.resPrime ∧ ∀ x, q.place (i x) = w.abv x := by
  let a := q.place.comp i.injective
  have hu : IsNonarchimedean a := by
    intro x y
    change q.place (i (x + y)) ≤ _
    rw [map_add]
    exact q.ultra _ _
  have hp : a u.resPrime.val = (u.resPrime.val : ℝ)⁻¹ := by
    change q.place (i _) = _
    rw [map_natCast, normalized]
  obtain ⟨w,hw⟩ := PPlace.exists_abv_eq hu u.resPrime.property hp
  refine ⟨w.val, Subtype.ext w.property, fun x => ?_⟩
  rw [hw]
  rfl

/-- Protect every place over every requested rational prime at once. -/
theorem cover (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) :
    ∃ U : Finset (FinPlace K), ∀ w : FinPlace K, w.resPrime ∈ S → w ∈ U := by
  have h : 0 < ∏ p ∈ S, p.val := Finset.prod_pos fun p _ => p.property.pos
  obtain ⟨U,_,hu⟩ := Other.enlarge (∅ : Finset (FinPlace K)) h
  exact ⟨U, fun w hw => hu w (Finset.dvd_prod_of_mem (fun p : Nat.Primes => p.val) hw)⟩

end
end Erdos366.Prices.LocalCost
