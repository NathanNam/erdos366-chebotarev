import SK401End
import SK392End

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


def y404 (a : Arena F B) (w : ν → ℝ) (i : I) (x : X) : B :=
  MvPolynomial.eval₂Hom a.emb (Sum.elim (a.x w) (fun j : ↥U => (a.x w j)⁻¹)) (r i x)

def amount404 (a : Arena F B) (w : ν → ℝ) (p : PriceAt B) : ℝ :=
  (Body.view p.lab Y.tap + ∑ i, (Leg.power p.lab (y404 U r a w i)).atSite (s i)).cost Y.env

omit [Nonempty X] in
theorem simultaneous404 [CharZero F] [Algebra.IsAlgebraic ℚ F] :
    ∃ (m : ℕ) (d : ℤ) (q : I → X → MvPolynomial ν F), d ≠ 0 ∧
      (∀ i x, q i x ∈ intPoly ν F) ∧
      ∀ (B : Type) [Field B] (a : Arena F B) (p : PriceAt B),
        a.Generic p → ∀ (w : ν → ℝ) i x, a.eval w (q i x) =
          ((d:B)*(∏ j ∈ U, a.x w j)^m) * y404 U r a w i x := by
  let :=  Fintype.ofFinite X
  obtain ⟨m,d,q,hd,hq,he⟩ := clear401 U (fun ix : I × X => r ix.1 ix.2)
  refine ⟨m,d,fun i x => q (i,x),hd,fun i x => hq (i,x),?_⟩
  intro B _ a p hp w i x
  apply he (i,x) B a.emb (a.x w)
  intro j _
  exact fun hz => by
    have h := hp.av_x w j
    rw [hz,map_zero] at h
    exact (Real.exp_pos _).ne h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.y404
#print axioms Erdos366.Skeleton.Neutral.amount404
#print axioms Erdos366.Skeleton.Neutral.simultaneous404
