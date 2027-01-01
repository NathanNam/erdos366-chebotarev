import SK255Leg
import SK255Power
import SK255Site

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


open PowerPrice Erdos366.Hermite
variable {F S X : Type} [Field F] [Algebra ℚ F] {ι : S → Type}
  [Fintype S] [∀ i, Fintype (ι i)] {L : PriceModel} [Algebra ℚ L.K]
local notation "ν₀" => Var X ι
variable [Finite X] [Nonempty X]

/-- All the deformed gear coefficients fit in the sum of unpenalized
power legs when the sites agree. This bound uses no factorial estimate. -/
theorem powerBody255 (R : Rig F X ι) (a : Plane) (ht : ∀ i, up (R.top i) = a)
    (hq : ∀ q : ℚ, L.av (algebraMap ℚ L.K q) ≤ 1)
    (B : ℕ) (Z : Matrix S S (MvPolynomial ν₀ F))
    (τ : F →+* L.K) (z : Option ν₀ → L.K)
    (hy : ∀ i x, L.av (R.signal τ (sig (z ∘ some)) i x) ≤ 1)
    (hz : ∀ i j, L.av (((1-z none) • Z.map (MvPolynomial.eval₂Hom τ (z ∘ some))) i j) ≤ 1)
    (hm : ∀ i k, L.av (PowerPrice.mark (z ∘ some) i k) ≤ 1) :
    (deform197 R.trial (wire250 (S:=S) R B Z)).mapCoeff (MvPolynomial.eval₂Hom τ z) ∈
      (∑ i, (Leg.power L (R.signal τ (sig (z ∘ some)) i)).atSite (up (R.top i))).lower := by
  let y := R.signal τ (sig (z ∘ some))
  let M := ∑ i, Leg.power L (y i)
  obtain ⟨hM,hi⟩ := signals255 L y hy
  simp_rw [ht]
  rw [← sameSite255]
  refine fold255 R.trial a ht M _ _ ?_
  intro k
  exact wireLeg255 M hM hq R B Z τ z hi hz hm k

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.powerBody255
