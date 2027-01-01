import SK1485End
import SK865End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

variable {a b y Z h : ℝ} {M N : ℕ}

def choice1486 := sqrt ((11+3*sqrt 17)/8)

theorem exact1486 :
    0 < choice1486 ∧ critical1485^2 = 1+4*choice1486^2 ∧
    theta1481 choice1486 = (sqrt 17-3)/4 ∧
    2*choice1486*exp (theta1481 choice1486) = jointConstant := by
  have h : 0 < choice1486 := by unfold choice1486; positivity
  have he : choice1486^2 = (11+3*sqrt 17)/8 := sq_sqrt (by positivity)
  have hp : 1 < critical1485 := by linarith only [critical_eq1485.1]
  have hs := sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  have hw : critical1485^2 = 1+4*choice1486^2 := by
    unfold critical1485
    nlinarith only [he,hs]
  have ht : theta1481 choice1486 = (sqrt 17-3)/4 := by
    rw [(subst1484 h hp hw).1]
    have hd : 0 < critical1485 - 1 := sub_pos.mpr hp
    field_simp
    unfold critical1485
    nlinarith only [hs]
  have hx : sqrt ((11 + 3 * sqrt 17)/2) = 2*choice1486 := by
    rw [show (11 + 3 * sqrt 17)/2 = (2*choice1486)^2 by linarith only [he]]
    exact sqrt_sq (by positivity)
  exact ⟨h,hw,ht,by rw [jointConstant,hx,ht]⟩

theorem best1486 (ha : 0 < a) :
    jointConstant ≤ 2*a*exp (theta1481 a) := by
  obtain ⟨hp,he,_,hc⟩ := exact1486
  rw [← hc,← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (exp_pos _).ne',log_mul (by positivity) (exp_pos _).ne',
    log_exp,log_exp]
  have hs : 1 < sqrt (1+4*a^2) := by
    simpa only [sqrt_one] using sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1)
      (show 1 < 1+4*a^2 by linarith only [sq_pos_of_pos ha])
  rw [(subst1484 hp (by linarith only [critical_eq1485.1]) he).2,
    (subst1484 ha hs (sq_sqrt (by positivity))).2]
  exact minimum1485 hs

def explicit1486 (N : ℕ) (Y : ℝ) :=
  log (1+Y^2+jointConstant*((N-1:ℕ):ℝ)*sqrt (1+Y^2))

theorem price1486 (N : ℕ) (Y : ℝ) :
    optimum1477 N Y ≤ explicit1486 N Y := by
  have hp : 0 < 1+Y^2 := by positivity
  have h := uniform1483 N Y (sqrt_pos.mpr hp) (sq_sqrt hp.le).symm exact1486.1
  rwa [sq_sqrt hp.le,exact1486.2.2.2] at h

section
open Gauss WindowPrice ScaledModel
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {T : Test1162 K} {κ : ℝ}
variable (F : Family1475 T) (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K)))
    (v₀ : FinPlace K) (X : List (Exact1162 T)) (a₀ : ℝ) (M₀ : Mean Factor)
    (hk : 0 < κ) (V : Finset (FinPlace K))

theorem explicitBound1486
    (hm : ∀ f : Factor → ℝ, Mean.Bdd f → ∀ u : Factor, M₀ (fun a => f (a*u)) = M₀ f)
    (hT : IsTotallyComplex K) (S : Set ℝ) (hS : S.Countable) (hd : Dense S)
    (hA : allowed1162 S T)
    (hX : ∀ t ∈ X, directions1162 S t.c.I ∧ directions1162 S t.c.J)
    (hsup : ∀ i x w, 1 < (w : FinPlace K).abv (arg1162 T i x) → w ∈ V) :
    difference1476 F D₀ Z₀ v₀ X a₀ M₀ hk V ≤ aggregate1478 F κ explicit1486 := by
  refine (adjustable1478 F D₀ Z₀ v₀ X a₀ M₀ hk V hm hT S hS hd hA hX hsup).trans ?_
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (price1486 (F.group i).n (F.group i).Y)
    (coeff_nonneg1478 F hk i)
  dsimp only [coeff1478] at h
  dsimp only
  linarith only [h]
end


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.choice1486
#print axioms Erdos366.Skeleton.Neutral.exact1486
#print axioms Erdos366.Skeleton.Neutral.best1486
#print axioms Erdos366.Skeleton.Neutral.explicit1486
#print axioms Erdos366.Skeleton.Neutral.price1486
#print axioms Erdos366.Skeleton.Neutral.explicitBound1486
