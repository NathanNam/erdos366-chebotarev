import B3Format

namespace Erdos366.Prices.Body
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K X Y Z D : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {W : Finset Plane → ℝ} {I : Type}

/-- Prices Lemma 3.14, lines 2129–2140, with literal sets of words.
The same nonzero tensor works for both assertions. The empty set and
the zeroth tensor power are allowed as well. -/
theorem conversion_of_bodies [Fintype D] [Nonempty D] (hv : IsNonarchimedean v)
    {A B : Format} {S : D → A.Index → K} {T : D → B.Index → K}
    (hs : Terms A.cut v S) (ht : Terms B.cut v T) :
    ∃ M : A.Index × B.Index → K, M ≠ 0 ∧ (A.cut.prod B.cut).Decay v M ∧
      ∀ P : Functional circleWidth v,
      (∃ r : ℝ, ↑r = ordinary P (A.cut.prod B.cut) M) ∧
      (∀ (F : Format) (V : D → F.Index → K), (∀ d, F.cut.Decay v (V d)) →
        ordinary P (B.cut.prod F.cut) (single T V) ≤
          ordinary P (A.cut.prod F.cut) (single S V) + ordinary P (A.cut.prod B.cut) M) ∧
      (∀ (m : ℕ) (Ω : Set (Fin m → D)) (F : Format) (V : Ω → F.Index → K),
        (∀ u, F.cut.Decay v (V u)) →
        ordinary P ((B.cut.pow m).prod F.cut) (words Subtype.val T V) ≤
          ordinary P ((A.cut.pow m).prod F.cut) (words Subtype.val S V) +
            m • ordinary P (A.cut.prod B.cut) M) := by
  obtain ⟨M,hn,hd,h⟩ := lemma_3_14 hv A.mass B.mass hs ht
  refine ⟨M,hn,hd,fun P => ?_⟩
  obtain ⟨hr,h1,hm⟩ := h P
  exact ⟨hr,fun F => h1 F.cut F.mass,
    fun m Ω F => hm m (I := Ω) Subtype.val F.cut F.mass⟩


end
end Erdos366.Prices.Body
