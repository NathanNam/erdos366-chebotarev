import SK1472End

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

def arch1473 {D : Type} [Fintype D] (g : D → Gal(K/ℚ)) (B : D → Band) (κ : ℝ) :=
  𝔼 φ, raw874 g φ B κ

variable (s : Signal1472 T)
def cost1473 (κ : ℝ) (M : ℕ) (Z : ℝ) :=
  s.sector.mass * (arch1473 s.g s.B κ +
    mass843 s.B κ / 2 * slack1466 M s.n Z (variance1470 s.f))

theorem add1473 (M N : ℕ) (Z V : ℝ) :
    slack1466 M N Z V = slack1466 M N Z 0 + V/Z^2 := by
  unfold slack1466
  ring

theorem equality1473 (κ : ℝ) (M : ℕ) (Z : ℝ) :
    (∑ v : InfinitePlace K, (Place.inf v).weight *
      (s.sector.mass * atPlace1472 s κ M Z v)) = cost1473 s κ M Z := by
  have ho : ∑ v : InfinitePlace K, (Place.inf v).weight = 1 := by
    simpa only [mul_one,Fintype.expect_const] using
      (places1471 (K:=K) (fun _ => 1)).symm
  unfold cost1473 atPlace1472 arch1473
  simp only [mul_left_comm (Place.inf _).weight s.sector.mass,← mul_sum]
  congr 1
  simp only [mul_add, sum_add_distrib]
  rw [fee1471, ← sum_mul,ho,one_mul]
  simp only [← mul_div_assoc,← Finset.sum_div]
  rw [variance1471,add1473 M s.n Z (variance1470 s.f)]
  ring

theorem averaged1473 (hk : 0 < κ) (hm : 0 < M) (hz : 0 < Z) :
    ∃ A : Block1162 T, Function.Injective A.col ∧ Set.range A.col = Set.range s.col ∧
      (∑ v : InfinitePlace K, (Place.inf v).weight * price510 T A κ v v.embedding) ≤
        cost1473 s κ M Z := by
  obtain ⟨A,hi,hr,hp⟩ := block1472 s hk hm hz
  refine ⟨A,hi,hr,?_⟩
  rw [← equality1473]
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hp v) (Place.inf v).weight_pos.le


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.arch1473
#print axioms Erdos366.Skeleton.Neutral.cost1473
#print axioms Erdos366.Skeleton.Neutral.add1473
#print axioms Erdos366.Skeleton.Neutral.equality1473
#print axioms Erdos366.Skeleton.Neutral.averaged1473
