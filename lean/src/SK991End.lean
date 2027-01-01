import SK981End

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


open Finset Real Sensor Profile Asymptotic
attribute [local instance] Cone.costs
variable {X D : Type} [Finite X] [Fintype D] (P : PriceModel)
set_option maxHeartbeats 7000000
set_option maxRecDepth 38000

def finite991 (f : X → P.K) (n : ℕ) : Leg P X :=
  Leg.span P (fun k : Fin (n+1) => f ^ k.val)
    (Submodule.subset_span ⟨0,pow_zero f⟩)

omit [Finite X] in
theorem generated991 (f : X → P.K) (n : ℕ) :
    (finite991 P f n).Gen (fun k : Fin (n+1) => f ^ k.val) :=
  Leg.gen_span _ _

theorem dominated991 (f : X → P.K) (n : ℕ) (hf : ∀ x, P.av (f x) ≤ 1) :
    finite991 P f n ≤ Leg.power P f :=
  (generated991 P f n).le fun k => (Leg.gen_power hf).mem k.val

theorem total991 (f : D → X → P.K) (n : D → ℕ) (H : ℝ)
    (hf : ∀ i x, P.av (f i x) ≤ 1) :
    (∑ i, (finite991 P (f i) (n i)).atSite (up H)) ≤
      ∑ i, (Leg.power P (f i)).atSite (up H) :=
  sum_le_sum fun i _ => Leg.atSite_mono (dominated991 P (f i) (n i) (hf i)) _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.finite991
#print axioms Erdos366.Skeleton.Neutral.generated991
#print axioms Erdos366.Skeleton.Neutral.dominated991
#print axioms Erdos366.Skeleton.Neutral.total991
