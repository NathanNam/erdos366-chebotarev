import I25Cold
import I25Regular

namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]
variable {a : Arena A B} {p : PriceAt B} {v : AbsoluteValue A ℝ}

open Erdos366.Prices.Laws

section
variable (A : Type) [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]

/-- The two sources in Prices 1088–1090. The local case is unrestricted
by any law, support, comparison, or surjectivity condition. In the
geometric case retain only the three parts of 1.3 used for 2.2. -/
inductive Source where
  | geometric (G : Functional circleWidth (trivAV A)) (ρ : PairLaws A)
      (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ) (hb : Budget G ρ)
  | localPrice (u : FinPlace ℚ) (t : ℝ) (ht : 0 < t) (q : LocalPair A u t)

end
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

def originalAV : Source A → AbsoluteValue A ℝ
  | .geometric .. => trivAV A
  | .localPrice _ _ _ q => q.av

def original (b : Source A) : PlanePrice (originalAV b) :=
  match b with
  | .geometric G _ _ _ _ => planar G (trivAV_ultra A)
  | .localPrice _ _ _ q => q.price

theorem source_lift [IsAlgClosed A] (b : Source A) : Nonempty (Lifted (original b)) := by
  cases b with
  | geometric G ρ hi hd hb =>
    exact lift_cold (corollary_2_2 hi hd hb) (primeIndex.symm ⟨2,Nat.prime_two⟩)
  | localPrice _ _ ht q => exact lift_local ht q

/-- Both alternatives are realized, including a single geometric
functional for the simultaneous comparison over the closure. -/
theorem source_actual :
    ∃ (G : Functional circleWidth (trivAV (AlgebraicClosure ℚ)))
      (ρ : PairLaws (AlgebraicClosure ℚ)) (hi : ImageLaws ρ)
      (hd : Laws.Dominates G ρ) (hb : Budget G ρ),
      Geometric G ∧ Marginals ρ ∧ ScaleRule (AlgebraicClosure ℚ) ∧
      Nonempty (Lifted (original (.geometric G ρ hi hd hb))) ∧
      ∀ (u : FinPlace ℚ) (t : ℝ) (ht : 0 < t),
        ∃ q : LocalPair (AlgebraicClosure ℚ) u t,
          Nonempty (Lifted (original (.localPrice u t ht q))) := by
  obtain ⟨G,ρ,hg,hm,hi,hr,hd,hb⟩ := theorem_1_3
  refine ⟨G,ρ,hi,hd,hb,hg,hm,hr,source_lift _,?_⟩
  intro u t ht
  obtain ⟨q,_⟩ := (support_ae hi u).exists
  exact ⟨changeScale ht q,source_lift _⟩

end
end Erdos366.Prices.Interp
