import IsolateHS

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
open GainLink.Packet NumberField Finset Station
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I J R K : Type} {k n : ℕ} [Field K] [NumberField K]

open Filter

variable {F : ℕ → I → Coord n J → K} {X : (K →ₐ[ℚ] ℂ) → I → Coord n J → ℂ}

/-- The same coefficient formula commutes with every complex embedding. -/
theorem commute (k : ℕ) (τ : K →ₐ[ℚ] ℂ) (B : I → Coord n J → K)
    (i : Incoming I J k) (c : Coord n (Remaining I J k)) :
    τ (expand k B i c) = expand k (fun v w => τ (B v w)) i c := by
  rcases i with ⟨i,_|⟨b,_|t⟩⟩|⟨j,t⟩
  · rcases c with i|⟨⟨d,e⟩|j,l⟩ <;> simp [expand,seed,chain,apply_ite τ]
  · rcases c with i|⟨w,l⟩ <;> simp [expand,feed,chain,apply_ite τ]
  · simp [expand,fresh,apply_ite τ]
  · simp [expand,fresh,apply_ite τ]

/-- Convergence requires no rate and introduces no dependence on cutoff. -/
theorem entry_limit (k : ℕ)
    (h : ∀ (τ : K →ₐ[ℚ] ℂ) i j, Tendsto (fun l => τ ((F l) i j)) atTop (𝓝 (X τ i j)))
    (τ : K →ₐ[ℚ] ℂ) (i : Incoming I J k) (c : Coord n (Remaining I J k)) :
    Tendsto (fun l => τ (expand k (F l) i c)) atTop (𝓝 (expand k (X τ) i c)) := by
  simp_rw [commute]
  rcases i with ⟨i,_|⟨b,_|t⟩⟩|⟨j,t⟩
  · rcases c with v|⟨⟨d,e⟩|j,l⟩
    · exact h τ i (.inl v)
    · exact tendsto_const_nhds
    · cases l
      · exact h τ i (.inr j)
      · exact (h τ i (.inr j)).neg
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
#print axioms commute
#print axioms entry_limit
