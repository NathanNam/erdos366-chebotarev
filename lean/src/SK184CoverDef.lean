import OAI.NumberTheory.Beal.NeutralSubstitution.Periods

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Beal
noncomputable section
set_option autoImplicit false

/-- A cover whose allowed powers have exponents divisible by e. -/
def CoversOrbit184 (p : Nat.Primes) (e : ℕ) {ι : Type} (D : ι → Band) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ (i : ι) (n : ℤ), (p.val : ℝ)^(n * (e : ℤ)) * u ∈ D i

theorem CoversOrbit184.covers {p : Nat.Primes} {e : ℕ} {ι : Type} {D : ι → Band}
    (h : CoversOrbit184 p e D) : NeutralSubstitution.Covers p D := by
  intro u hu
  obtain ⟨i,n,hn⟩ := h u hu
  exact ⟨i,n * (e : ℤ),hn⟩

theorem CoversOrbit184.scale {p : Nat.Primes} {e : ℕ} {ι : Type} {D : ι → Band}
    (h : CoversOrbit184 p e D) {c : ℝ} (hc : 0 < c) :
    CoversOrbit184 p e (fun i => (D i).scale c hc) := by
  intro u hu
  obtain ⟨i,n,hn⟩ := h (u / c) (div_pos hu hc)
  exact ⟨i,n,by simpa [Band.mem_scale,mul_div_assoc] using hn⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.CoversOrbit184
#print axioms Erdos366.Skeleton.Neutral.CoversOrbit184.covers
#print axioms Erdos366.Skeleton.Neutral.CoversOrbit184.scale
