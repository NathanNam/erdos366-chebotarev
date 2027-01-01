import P18Step

namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet

variable {S A ι : Type} [CommRing S] [CommRing A] {m : ℕ}
variable (ξ : ι → S) (θ : ι → S →+* A) (L : Col S m →ₗ[S] (ι → S))
variable [Fintype ι] [DecidableEq ι]

/-- Every vector of orders is reached by single increments. -/
theorem counts_induct (P : (ι → ℕ) → Prop) (base : P 0)
    (step : ∀ k i, P k → P (bump k i)) (k : ι → ℕ) : P k := by
  suffices ∀ n : ℕ, ∀ l : ι → ℕ, (∑ j, l j) ≤ n → P l from this _ k le_rfl
  intro n
  induction n with
  | zero =>
    intro l h
    have hl : l = 0 := by
      funext i
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := l)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h)
    exact hl.symm ▸ base
  | succ n ih =>
    intro l h
    by_cases hl : l = 0
    · exact hl.symm ▸ base
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hl
    change l i ≠ 0 at hi
    let k' := fun j => l j - if j = i then 1 else 0
    have eq : l = bump k' i := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [bump,k',Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.pos_of_ne_zero hi))]
      · simp [bump,k',hj]
    rw [eq] at h ⊢
    unfold bump at h
    rw [Finset.sum_add_distrib] at h
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
    exact step _ i (ih _ (Nat.le_of_succ_le_succ h))

theorem all_frames [IsDomain A] [ValuationRing A]
    (hr : ∀ i, IsRegular (ξ i)) (hker : ∀ i a, θ i a = 0 ↔ ξ i ∣ a)
    (hs : ∀ i, Function.Surjective (θ i)) (hw : ∀ k i, Witness ξ θ L k i)
    (k : ι → ℕ) :
    Framed ξ L k ∧ ∀ i, PrincipalRead ξ θ L k i ∧ Framed ξ L (bump k i) := by
  have step := fun l i => next_frame ξ θ L l i (hr i) (hker i) (hs i) (hw l i)
  have fr := counts_induct (Framed ξ L) (ready ξ L) (fun l i h => (step l i h).2) k
  exact ⟨fr,fun i => step k i fr⟩

end
end Erdos366.Layer
