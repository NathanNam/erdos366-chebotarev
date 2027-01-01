import A13Fiber
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {p : ℕ}

/-- The full fiber above w already lies over its residue characteristic p. -/
def pfiberEquiv (i : K →+* F) (w : PPlace K p) :
    {u : PPlace F p // u.comap i = w} ≃ FinPlace.Above i w.val where
  toFun u := ⟨u.val.val, congrArg Subtype.val u.property⟩
  invFun u := ⟨⟨u.val, by rw [← FinPlace.resPrime_comap i, u.property, w.property]⟩,
    Subtype.ext u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Summing the masses of places above a specified subfield place recovers
its exact local weight, with p fixed throughout. -/
theorem pweight_comap (i : K →+* F) (w : PPlace K p) :
    (∑ u : PPlace F p, if u.comap i = w then u.val.place.weight else 0) =
      w.val.place.weight := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun u : PPlace F p => u.comap i = w)
    _ (by simp), ← Place.sum_weight_above i w.val.place,
    ← (FinPlace.aboveEquiv i w.val).sum_comp, ← (pfiberEquiv i w).sum_comp]
  rfl

theorem pweight_one (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    (∑ u : PPlace K p, u.val.place.weight) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let w := Classical.arbitrary (PPlace ℚ p)
  simpa only [Subsingleton.elim (_ : PPlace ℚ p) w, ite_true, Place.rat_weight]
    using pweight_comap (Rat.castHom K) w

/-- A finite sum over distinct rational places and all their lifts
does not repeat any finite place of K. -/
theorem pplace_sum_le {f : FinPlace K → ℝ} (hn : ∀ w, 0 ≤ f w) (hs : Summable f)
    (s : Finset (FinPlace ℚ)) :
    ∑ v ∈ s, (∑ w : PPlace K v.resPrime.val, f w.val) ≤ ∑' w, f w := by
  let φ : (Σ v : FinPlace ℚ, PPlace K v.resPrime.val) → FinPlace K := fun a => a.2.val
  have hi : Function.Injective φ := by
    rintro ⟨v,w⟩ ⟨v',w'⟩ (e : w.val = w'.val)
    have ev : v = v' := FinPlace.rat_resPrime_injective
      (Subtype.ext (by rw [← w.property, ← w'.property, e]))
    subst v'
    exact congrArg (Sigma.mk v) (Subtype.ext e)
  let u := s.sigma (fun v => (Finset.univ : Finset (PPlace K v.resPrime.val)))
  have h := hs.sum_le_tsum (u.image φ) (fun w _ => hn w)
  rw [Finset.sum_image hi.injOn] at h
  rw [Finset.sum_sigma' s (fun v => (Finset.univ : Finset (PPlace K v.resPrime.val)))
    (fun _ w => f w.val)]
  exact h

end
end Erdos366.Prices.Laws
