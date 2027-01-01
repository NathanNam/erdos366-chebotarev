import SK1490End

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


open scoped BigOperators
open Finset WindowPrice Profile Gauss ScaledModel Erdos366.Chain Erdos366.Register Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 6800000
set_option maxRecDepth 42000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {T : Test1162 K}
    {κ Z : ℝ} {M : ℕ}

variable (F : Family1475 T) (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K)))
    (v₀ : FinPlace K) (X : List (Exact1162 T)) (a : ℝ) (M₀ : Mean Factor)
    (hk : 0 < κ) (V : Finset (FinPlace K))


def spectral51 : Prop :=
  (∀ (T : Test1162 K) (F : Family1475 T) (X : List (Exact1162 T))
      (a : ℝ) (M₀ : Mean Factor) (κ : ℝ) (hk : 0 < κ) (V : Finset (FinPlace K)),
    (∀ f : Factor → ℝ, Mean.Bdd f → ∀ u : Factor, M₀ (fun t => f (t*u)) = M₀ f) →
    IsTotallyComplex K → ∀ S : Set ℝ, S.Countable → Dense S → allowed1162 S T →
    (∀ t ∈ X, directions1162 S t.c.I ∧ directions1162 S t.c.J) →
    (∀ i x w, 1 < (w : FinPlace K).abv (arg1162 T i x) → w ∈ V) →
    difference1476 F D₀ Z₀ v₀ X a M₀ hk V ≤ aggregate1478 F κ optimum1477 ∧
    difference1476 F D₀ Z₀ v₀ X a M₀ hk V ≤ aggregate1478 F κ explicit1486 ∧
    ∀ useExplicit : Fin F.q → Prop,
    difference1476 F D₀ Z₀ v₀ X a M₀ hk V ≤
      ∑ i, let U := F.group i
           U.mass * U.d * (arch1473 U.g U.B κ + mass843 U.B κ / 2 *
             (if useExplicit i then explicit1486 U.n U.Y else optimum1477 U.n U.Y))) ∧
  (∀ {D I : Type} [Fintype D] [Fintype I] (g : D → Gal(K/ℚ))
      (e : I ↪ D) (J : D → ℝ × ℝ), (∀ j, j ∉ Set.range e → (J j).1 = (J j).2) →
      width1488 J = width1488 (J ∘ e) ∧
      interaction1488 g J = interaction1488 (g ∘ e) (J ∘ e)) ∧
  (∀ {D : Type} [Fintype D] (g : D → Gal(K/ℚ)) (B : D → Band) (κ : ℝ),
    width1488 (fun i => endpoints837 κ (B i)) = mass843 B κ ∧
    interaction1488 g (fun i => endpoints837 κ (B i)) = arch1473 g B κ) ∧
  ∀ {D : Type} [Fintype D] (g : D → Gal(K/ℚ)) {R : Type} {l : Filter R}
    {J : R → D → ℝ × ℝ} {J₀ : D → ℝ × ℝ},
    (∀ i, Tendsto (fun x => J x i) l (𝓝 (J₀ i))) →
    ∀ {y : R → ℝ}, Tendsto y l atTop →
    ∀ n : R → ℕ, (∀ i, n i ≤ Fintype.card D) →
    Tendsto (fun x => main1489 g (J x) (n x) (y x) -
      (width1488 (J x) * Real.log (y x) + interaction1488 g J₀)) l (𝓝 0)

theorem proof51 : spectral51 D₀ Z₀ v₀ := by
  refine ⟨?_, fun g e J h => erase1490 g e J h, fun g B r => physical1488 g B r,
    by
      intro D inst g R l J J₀ hj y hy n hn
      exact limit1489 g hj hy n hn⟩
  intro T F X a M₀ κ hk V hm hT S hS hd hA hX hsup
  have hu := adjustable1478 F D₀ Z₀ v₀ X a M₀ hk V hm hT S hS hd hA hX hsup
  refine ⟨hu,explicitBound1486 F D₀ Z₀ v₀ X a M₀ hk V hm hT S hS hd hA hX hsup,?_⟩
  intro useExplicit
  refine hu.trans (sum_le_sum fun i _ => ?_)
  dsimp only
  split
  · have h := mul_le_mul_of_nonneg_left (price1486 (F.group i).n (F.group i).Y)
      (coeff_nonneg1478 F hk i)
    dsimp only [coeff1478] at h
    linarith only [h]
  · exact le_rfl

example : spectral51 D₀ Z₀ v₀ := proof51 D₀ Z₀ v₀

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.spectral51
#print axioms Erdos366.Skeleton.Neutral.proof51
