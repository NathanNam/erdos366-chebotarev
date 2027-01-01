import SK1477End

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

open Real

def aggregate1478 (κ : ℝ) (p : ℕ → ℝ → ℝ) :=
  ∑ i, let g := F.group i
       g.mass * g.d * (arch1473 g.g g.B κ + mass843 g.B κ / 2 * p g.n g.Y)

def coeff1478 (κ : ℝ) (i : Fin F.q) :=
  let g := F.group i
  g.mass * g.d * (mass843 g.B κ / 2)

omit [IsGalois ℚ K] in
theorem coeff_nonneg1478 (hk : 0 < κ) (i : Fin F.q) : 0 ≤ coeff1478 F κ i := by
  have hm := positive1474 (F.group i)
  exact mul_nonneg (mul_nonneg hm.le (Nat.cast_nonneg _))
    (div_nonneg (sum_nonneg fun j _ => sub_nonneg.mpr
      (div_lt_div_of_pos_left hk ((F.group i).B j).pos ((F.group i).B j).lt).le) (by norm_num))

theorem infimum1478 (h : ∀ (m : Fin F.q → ℕ) (z : Fin F.q → ℝ), (∀ i, 0 < m i) →
    (∀ i, 0 < z i) → difference1476 F D₀ Z₀ v₀ X a M₀ hk V ≤ bill1475 F m z κ) :
    difference1476 F D₀ Z₀ v₀ X a M₀ hk V ≤ aggregate1478 F κ optimum1477 := by
  apply le_of_forall_pos_le_add
  intro ε he
  let R := ∑ i, coeff1478 F κ i
  have hr : 0 ≤ R := sum_nonneg fun i _ => coeff_nonneg1478 F hk i
  have hu : 0 < R + 1 := by positivity
  let δ := ε/(R+1)
  have hd : 0 < δ := div_pos he hu
  choose m z hm hz hb using fun i => near1477 (F.group i).n (F.group i).Y hd
  have ht : R * δ ≤ ε := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    hd.le).trans_eq (mul_div_cancel₀ _ hu.ne')
  refine (h m z hm hz).trans (le_trans ?_ (add_le_add le_rfl ht))
  unfold R aggregate1478 bill1475
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hx := mul_le_mul_of_nonneg_left (hb i).le (coeff_nonneg1478 F hk i)
  simp only [fee1474,coeff1478] at hx ⊢
  linarith only [hx]

theorem adjustable1478
    (hm : ∀ f : Factor → ℝ, Mean.Bdd f → ∀ u : Factor, M₀ (fun a => f (a*u)) = M₀ f)
    (hT : IsTotallyComplex K) (S : Set ℝ) (hS : S.Countable) (hd : Dense S)
    (hA : allowed1162 S T)
    (hX : ∀ t ∈ X, directions1162 S t.c.I ∧ directions1162 S t.c.J)
    (hsup : ∀ i x w, 1 < (w : FinPlace K).abv (arg1162 T i x) → w ∈ V) :
    difference1476 F D₀ Z₀ v₀ X a M₀ hk V ≤ aggregate1478 F κ optimum1477 := by
  apply infimum1478
  intro m z hM hz
  exact grouped1476 F D₀ Z₀ v₀ X a M₀ hk V m z hM hz hm hT S hS hd hA hX hsup


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.aggregate1478
#print axioms Erdos366.Skeleton.Neutral.coeff1478
#print axioms Erdos366.Skeleton.Neutral.coeff_nonneg1478
#print axioms Erdos366.Skeleton.Neutral.infimum1478
#print axioms Erdos366.Skeleton.Neutral.adjustable1478
