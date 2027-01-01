import U18Theta

namespace Global366.SlotEnergy
open Erdos366.Embedding Global366.Jet.L62 OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- An automorphism of the tilt acts bijectively on the actual set of
Teichmüller representatives. No equivariance of a chosen section is needed. -/
theorem local_witt_mem (p : Nat.Primes) (r : Tilt p ≃+* Tilt p) (u : (prism p).A) :
    u ∈ (prism p).T ↔ liftWitt p r u ∈ (prism p).T := by
  constructor
  · intro hu
    rw [← bracket_reduction p u hu, lift_bracket]
    exact bracket_mem p _
  · intro hu
    obtain ⟨z,hz⟩ := r.surjective (reduction p (liftWitt p r u))
    have he : bracket p z = u := by
      apply (liftWitt p r).injective
      rw [lift_bracket, hz, bracket_reduction _ _ hu]
    exact he ▸ bracket_mem p z

/-- The same isometry lifts to the given Witt prism, preserving its
representatives in both directions and intertwining θ and every Frobenius. -/
theorem local_witt (p : Nat.Primes) (g : ℂ_[p] ≃+* ℂ_[p]) (hg : ∀ z, ‖g z‖ = ‖z‖) :
    ∃ e : (prism p).A ≃+* (prism p).A,
      (∀ u, u ∈ (prism p).T ↔ e u ∈ (prism p).T) ∧
      (∀ u, (prism p).θ (e u) = g ((prism p).θ u)) ∧
      ∀ j u, (prism p).frob j (e u) = e ((prism p).frob j u) := by
  let m : Erdos366.Embedding.Motion p := ⟨g,hg⟩
  exact ⟨liftWitt p (tiltAut m), local_witt_mem p (tiltAut m),
    theta_aut m, lift_frob p (tiltAut m)⟩

#print axioms local_witt_mem
#print axioms local_witt
end
end Global366.SlotEnergy
