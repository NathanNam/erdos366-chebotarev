import L63End

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Global366.Jet.L62 Global366.Jet.L63 OAI.NumberTheory.Beal.Jets
open Global366 Global366.SymStep Global366.Jet

/-- Remove a single Teichmüller digit in the actual coefficient ring. -/
theorem digit (q : Nat.Primes) (a : (prism q).A) :
    ∃ b : (prism q).A, a = bracket q (reduction q a) + (q.val : (prism q).A) * b := by
  have h : (q.val : (prism q).A) ∣ a - bracket q (reduction q a) := by
    rw [← Ideal.mem_span_singleton, ← ker_reduction, RingHom.mem_ker,
      map_sub, reduction_bracket, sub_self]
  obtain ⟨b,hb⟩ := h
  exact ⟨b, by rw [← hb, add_sub_cancel]⟩

/-- Any enlargement of the cutoff ideal is detected on the last p-layer
by a bracket of valuation strictly below the cutoff. -/
theorem peel (q : Nat.Primes) {w : Tilt q} (hw : w ≠ 0) (k : ℕ)
    (J : Ideal (prism q).A)
    (hp : (q.val : (prism q).A)^(k+1) ∈ J) (ht : bracket q w ∈ J)
    (hz : ∀ z : Tilt q, z ≠ 0 → nu q z < nu q w →
      (q.val : (prism q).A)^k * bracket q z ∉ J) :
    J = Ideal.span ({(q.val : (prism q).A)^(k+1), bracket q w} : Set _) := by
  let p := (q.val : (prism q).A)
  have step (i : ℕ) (hi : i ≤ k+1) :
      J ≤ Ideal.span ({p^i, bracket q w} : Set _) := by
    induction i with
    | zero =>
      intro a _
      exact Ideal.mem_span_pair.mpr ⟨a,0,by simp⟩
    | succ i ih =>
      intro a ha
      obtain ⟨u,v,he⟩ := Ideal.mem_span_pair.mp (ih (by omega) ha)
      obtain ⟨b,hb⟩ := digit q u
      change u = bracket q (reduction q u) + p * b at hb
      have hu : u * p^i ∈ J := by
        have hd := J.sub_mem ha (J.mul_mem_left v ht)
        rwa [← he, add_sub_cancel_right] at hd
      have hk : p^k * u ∈ J := by
        have hd := J.mul_mem_left (p^(k-i)) hu
        rw [mul_comm u, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (show i ≤ k by omega)] at hd
        exact hd
      have hz' : p^k * bracket q (reduction q u) ∈ J := by
        have hd := J.sub_mem hk (J.mul_mem_right b hp)
        change p^k * u - p^(k+1) * b ∈ J at hd
        rw [pow_succ, mul_assoc, ← mul_sub, show u - p*b = bracket q (reduction q u) from
          sub_eq_of_eq_add hb] at hd
        exact hd
      have hd : bracket q w ∣ bracket q (reduction q u) := by
        by_cases h0 : reduction q u = 0
        · rw [h0, bracket_zero]
          exact dvd_zero _
        exact cutoff_dvd q hw h0 (le_of_not_gt (fun h => hz _ h0 h hz'))
      obtain ⟨d,hd⟩ := hd
      apply Ideal.mem_span_pair.mpr
      refine ⟨b, v + p^i*d, ?_⟩
      rw [← he]
      rw [hd] at hb
      rw [hb]
      ring
  refine le_antisymm (step (k+1) le_rfl) ?_
  rw [Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
  exact ⟨hp,ht⟩

end
end Erdos366.Action

