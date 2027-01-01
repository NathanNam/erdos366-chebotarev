import D57Source

namespace Erdos366.Affine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Erdos366.Chain Erdos366.Edge

variable {ι n : Type} [Fintype n] [DecidableEq n]

/-- Spectral 3541–3552, 4085–4094 and 4475–4480. In units of 1/b all
phase weights, and all strictly ordered head differences, absorb the
cost κ M of one D. The threshold precedes the choice of t = t₀ and
does not depend on b. Coverage excludes uncontrolled extra variables. -/
theorem spacing (ρ : ι → ℝ) (bs : List (Link ι n)) (e : n → ι)
    (l : n → ℝ) (κ M C : ℝ) (hl : ∀ i, 0 < l i)
    (hlb : ∀ a ∈ bs, ∀ i, 0 < a.l i)
    (hc : ∀ j, (∃ i, e i = j) ∨ j ∈ used bs) :
    ∃ N : ℝ, 0 < N ∧ ∀ S ≥ N, ∀ t : ℝ, |t| ≤ C*S → ∀ w : ι → ℝ,
      (∀ i, w (e i) = (S^2-t)*l i + κ*ρ (e i)) →
      (∀ a ∈ bs, ∀ i, w (a.e i) = S*a.l i + κ*ρ (a.e i)) →
      (∀ j, κ*M ≤ w j) ∧ (∀ i k, l k < l i → κ*M ≤ w (e i) - w (e k)) := by
  obtain ⟨A,hA⟩ := column_upper fun i => (κ*M - κ*ρ (e i)) / l i
  obtain ⟨B,hB⟩ := column_upper fun q : Fin bs.length × n =>
    (κ*M - κ*ρ ((bs.get q.1).e q.2)) / (bs.get q.1).l q.2
  obtain ⟨G,hG⟩ := column_upper fun q : n × n =>
    (κ*M - κ*ρ (e q.1) + κ*ρ (e q.2)) / (l q.1 - l q.2)
  refine ⟨max 1 (max (C+1) (max A (max B G))),
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro S hS t ht w hw hw'
  obtain ⟨hs,hC,ha,hb,hg⟩ := (show 1 ≤ S ∧ C+1 ≤ S ∧ A ≤ S ∧ B ≤ S ∧ G ≤ S by
    simpa only [max_le_iff] using hS)
  have hstep : S ≤ S^2 - t := by
    have h₁ := mul_le_mul_of_nonneg_right hC (zero_le_one.trans hs)
    have h₂ := (le_abs_self t).trans ht
    linarith only [h₁,h₂]
  constructor
  · intro j
    rcases hc j with ⟨i,rfl⟩ | ⟨a,ha',i,rfl⟩
    · rw [hw,← sub_le_iff_le_add]
      exact (div_le_iff₀ (hl i)).mp ((hA i).trans (ha.trans hstep))
    obtain ⟨u,rfl⟩ := List.mem_iff_get.mp ha'
    rw [hw' _ ha',← sub_le_iff_le_add]
    exact (div_le_iff₀ (hlb _ ha' i)).mp ((hB (u,i)).trans hb)
  intro i k hik
  have hh : κ*M - κ*ρ (e i) + κ*ρ (e k) ≤ (S^2-t) * (l i - l k) :=
    (div_le_iff₀ (sub_pos.mpr hik)).mp ((hG (i,k)).trans (hg.trans hstep))
  rw [hw,hw]
  linarith only [hh]

end
end Erdos366.Affine
