import U68Source

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Global366 Global366.SymStep Global366.Jet
open Global366.Jet.L62 Global366.Jet.L63 OAI.NumberTheory.Beal.Jets
open Erdos366.Jets

/-- Cancel the multiplier modulo the cutoff. No order or energy
positivity is required. The relation is the top congruence of 6.3. -/
theorem span_pair_colon {S : Type} [CommRing S] {c t d : S} {L : ℕ}
    (hc : ∀ a : S, t ∣ c * a → t ∣ a)
    (h : c^L ∈ Ideal.span ({t,d} : Set S)) :
    ∃ η : S, ∀ z : S, η * z ∈ Ideal.span ({c^L,t} : Set S) ↔
      z ∈ Ideal.span ({t,d} : Set S) := by
  obtain ⟨b,η,he⟩ := Ideal.mem_span_pair.mp h
  have hd : t ∣ c^L - η * d := ⟨b,by rw [← he,add_sub_cancel_right,mul_comm]⟩
  have hr := regular_factor hc hd
  refine ⟨η,fun z => ?_⟩
  rw [Ideal.mem_span_pair, Ideal.mem_span_pair]
  constructor
  · rintro ⟨u,v,hz⟩
    have hdiv : t ∣ z - u*d := by
      apply hr
      refine ⟨u*b+v,?_⟩
      rw [mul_sub,← hz,← he]
      ring
    obtain ⟨y,hy⟩ := hdiv
    exact ⟨y,u,by rw [mul_comm y,← hy,sub_add_cancel]⟩
  · rintro ⟨u,v,rfl⟩
    refine ⟨v,η*u-v*b,?_⟩
    rw [← he]
    ring

/-- A membership test for the slot ideal using just one multiplier
on the tensor master. This includes order zero. -/
theorem jet_colon {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {u : Tilt p} {j n L : ℕ} (s : ℤ) (g : Fontaine.Branch p K) (hu : u ≠ 0)
    (hE : (p.val:ℝ)^s * nu p u ≤ (n:ℝ)*Real.log p.val) (hL : j+n-1 ≤ L) :
    ∃ η : (prism p).R K, ∀ z : (prism p).R K,
      η * z ∈ floorIdeal K u L ↔ z ∈ slotJet s g u j := by
  let _ := slot_free (prism p) K
  have hp : (p.val : (prism p).R K)^L ∈ slotJet s g u j :=
    floor_le s g hu hu le_rfl hE hL (Ideal.subset_span (Set.mem_insert _ _))
  exact span_pair_colon (d := (slotXi (prism p) s g)^j)
    (regular_p p ((prism p).R K) hu) hp

end
end Erdos366.Action

