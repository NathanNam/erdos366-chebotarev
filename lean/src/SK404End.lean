import SK404Simultaneous
import SK403End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Gauss Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {ν μ F X I B : Type} [Field F] [Field B]
    [Finite X] [Nonempty X] [Fintype I] (Y : Trial F μ X) (s : I → Plane)
    [Finite ν] (U : Finset ν) (r : I → X → MvPolynomial (ν ⊕ ↥U) F)
set_option maxHeartbeats 7800000


variable {K : Type} [Field K] [NumberField K] [CharZero F] [Algebra.IsAlgebraic ℚ F]
  {ι : K →+* F} (S : Gauss.System ι)

theorem transport404 :
    ∃ T : Trial F ν X, ∀ w : ν → ℝ, (∀ i ∈ U, w i = 0) →
      ((∀ i x, S.cold.av (y404 U r S.arena w i x) ≤ 1) →
        S.coldPrice T w = amount404 Y s U r S.arena w S.cold) ∧
      (∀ p : PriceAt S.B, S.arena.Generic p →
        (∀ i x, p.av (y404 U r S.arena w i x) ≤ 1) →
        T.price S.arena p w ≤ amount404 Y s U r S.arena w p) := by
  obtain ⟨m,d,q,hd,hq,he⟩ := simultaneous404 U r
  refine ⟨trial402 Y s q hq,?_⟩
  intro w hw
  constructor
  · intro hy
    exact price402 Y s q hq S.arena S.cold w _ _
      (exact403 U w S hw m d hd) hy (he _ S.arena S.cold S.generic_cold w)
  · intro p hp hy
    exact upper403 Y s q hq S.arena p w _ _
      (sampled403 U w S.arena p hp hw m d) hy (he _ S.arena p hp w)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.transport404
