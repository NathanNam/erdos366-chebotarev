import IsolateHSPoly

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
open GainLink.Packet NumberField Finset Station
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I J R K : Type} {k n : ℕ} [Field K] [NumberField K]

open Filter
variable {b m : ℕ} {H : ℝ} {x y : K}
variable {L : Type} [Fintype L] [Fintype I] [Fintype J]

/-- The algebraic part of the extension. No convergence or norm hypothesis
on the expanded rows is included. -/
def Graded (D : Inputs x y (Incoming I J k) (Remaining I J k) L n)
    (B : I → Coord n J → K) : Prop :=
  ∃ P : D.Plans, P.c = D.flag.c ∧ P.d = D.flag.d ∧ P.old = expand k B

theorem transfer [IsGalois ℚ K]
    (D : Inputs x y (Incoming I J k) (Remaining I J k) L n)
    (hn : 1 ≤ n) (hc : Fintype.card I + Fintype.card J ≤ b*(n+1))
    (F : ℕ → I → Coord n J → K)
    (X : (K →ₐ[ℚ] ℂ) → I → Coord n J → ℂ)
    (ht : ∀ (τ : K →ₐ[ℚ] ℂ) i a, Tendsto (fun l => τ (F l i a)) atTop (𝓝 (X τ i a)))
    (hx : ∀ τ, Inputs.idealHS2 X τ ≤ (H * (n:ℝ)^m)^2)
    (hg : ∀ l, Graded D (F l))
    (hi : D.Ideal (fun τ => expand k (X τ))) :
    Approximable D (factorHS k b H) (max 1 m) := by
  unfold Graded at hg
  choose P hP using hg
  refine ⟨P,fun τ => expand k (X τ),fun l => (hP l).1,fun l => (hP l).2.1,?_,hi,
          fun τ => poly k hn hc τ (hx τ)⟩
  intro τ i a
  simp_rw [fun l => (hP l).2.2]
  exact entry_limit k ht τ i a

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
#print axioms transfer
