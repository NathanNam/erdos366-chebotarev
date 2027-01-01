import SK184Periods

/- Adapted from OAI/NumberTheory/Beal/NeutralSubstitution/Periods.lean.
The selector is restricted to admissible primes. Distinct conjugates
can use unrelated sets of bands with their own bounded gaps. -/
namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {ok : Nat.Primes → Prop} {ι : Type} [Fintype ι] {N : ι → ℕ}

/-- Index the candidate periods by entire tuples of choices of a translate.
If all candidates failed, each could report a different failing label.
The tuple found at the simultaneous translate defeats its own label. -/
theorem dense184 (hs : supply184 ok) (R : ℝ)
    (f : ∀ i, Fin (N i) → ℝ) (A : ι → ℝ → Prop)
    (h : ∀ i, ∀ᶠ t in atTop, ∃ k, A i (t + f i k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Nat.Primes, ok p ∧ R ≤ log p.val ∧
      ∀ i, ∀ B y : ℝ, ∃ t ≥ B, A i t ∧ close184 ε (log p.val) t y := by
  let J := ∀ i, Fin (N i)
  let e := Fintype.equivFin J
  obtain ⟨P,hP,T,_,hc⟩ := crt184 hs R (Fintype.card J) hε
  by_contra! hbad
  choose i B y hy using (fun j => hbad (P j) (hP j).1 (hP j).2)
  let u := fun j => f (i j) (e.symm j (i j))
  have ht : ∀ᶠ t in atTop, ∀ j, B j ≤ t + u j := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop (B j - u j)] with t ht
    exact sub_le_iff_le_add.mp ht
  obtain ⟨t,ht⟩ := eventually_atTop.mp ((eventually_all.mpr h).and ht)
  obtain ⟨x,hx,hxy⟩ := hc (fun j => y j - u j - t)
  obtain ⟨hr,hb⟩ := ht (t + x) (le_add_of_nonneg_right hx.1)
  choose w hw using hr
  let j := e w
  have ha : A (i j) (t+x+u j) := by
    have hj : e.symm j = w := e.symm_apply_apply _
    unfold u
    rw [hj]
    exact hw _
  apply hy j _ (hb j) ha
  obtain ⟨k,hk⟩ := hxy j
  exact ⟨k, by rw [show t+x+u j-y j = x - (y j - u j - t) by ring];exact hk⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.dense184
