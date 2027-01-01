import SK1473End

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

structure Group1474 (T : Test1162 K) where
  n : ℕ
  pos : 0 < n
  d : ℕ
  hd : 0 < d
  g : Fin n → Gal(K/ℚ)
  B : Fin n → Band
  disjoint : ∀ i j, i ≠ j → g i = g j → (B i).hi ≤ (B j).lo ∨ (B j).hi ≤ (B i).lo
  col : Fin d → Fin n → Fin T.m
  inject : Function.Injective (fun ij : Fin d × Fin n => col ij.1 ij.2)
  bands : ∀ a i, T.band (col a i) = B i
  sector : Fin d → Sector
  mass : ℝ
  same : ∀ a, (sector a).mass = mass
  f : Fin d → T.X → K
  full : ∀ a i, full1162 T (col a i) ∧ (T.w (col a i)).cut.I = sector a
  conjugate : ∀ a i x, arg1162 T (col a i) x = g i (f a x)
  Y : ℝ
  nonneg : 0 ≤ Y
  bound : (𝔼 a, variance1470 (f a)) ≤ Y^2

variable (U : Group1474 T)
def signal1474 (a : Fin U.d) : Signal1472 T where
  n := U.n
  pos := U.pos
  g := U.g
  B := U.B
  disjoint := U.disjoint
  col := U.col a
  inject := fun i j h => congrArg Prod.snd (show (a,i) = (a,j) from U.inject h)
  bands := U.bands a
  sector := U.sector a
  f := U.f a
  full := U.full a
  conjugate := U.conjugate a

omit [IsGalois ℚ K] in
theorem positive1474 : 0 < U.mass := by
  rw [← U.same ⟨0,U.hd⟩]
  exact Sector.mass_pos _

def fee1474 (κ : ℝ) (M : ℕ) (Z : ℝ) :=
  U.mass * U.d * (arch1473 U.g U.B κ +
    mass843 U.B κ / 2 * slack1466 M U.n Z (U.Y^2))

theorem group1474 (hk : 0 < κ) (M : ℕ) (Z : ℝ) :
    (∑ a, cost1473 (signal1474 U a) κ M Z) ≤ fee1474 U κ M Z := by
  have hr : 0 ≤ mass843 U.B κ :=
    sum_nonneg fun i _ => sub_nonneg.mpr (div_lt_div_of_pos_left hk (U.B i).pos (U.B i).lt).le
  have hm := positive1474 U
  have hd : 0 < (U.d:ℝ) := by exact_mod_cast U.hd
  have hv := U.bound
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,div_le_iff₀ hd] at hv
  have he : (∑ a, slack1466 M U.n Z (variance1470 (U.f a))) ≤
      U.d * slack1466 M U.n Z (U.Y^2) := by
    conv_lhs =>
      enter [2,a]
      rw [add1473]
    rw [add1473 M U.n Z (U.Y^2),mul_add,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div,← mul_div_assoc,mul_comm _ (U.Y^2)]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hv (sq_nonneg Z))
  have he' := mul_le_mul_of_nonneg_left he (div_nonneg hr (by norm_num : (0:ℝ) ≤ 2))
  unfold cost1473 fee1474
  simp only [signal1474,U.same,← mul_sum,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm.le
  rw [Finset.mul_sum] at he'
  rw [mul_add,mul_left_comm (U.d:ℝ) (mass843 U.B κ/2)]
  exact add_le_add le_rfl he'


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Group1474
#print axioms Erdos366.Skeleton.Neutral.signal1474
#print axioms Erdos366.Skeleton.Neutral.positive1474
#print axioms Erdos366.Skeleton.Neutral.fee1474
#print axioms Erdos366.Skeleton.Neutral.group1474
