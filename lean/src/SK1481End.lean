import SK1480End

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

def pick1481 (N : ℕ) (a y : ℝ) := max 1 ⌈a * ((N-1:ℕ):ℝ) / y⌉₊
def weight1481 (a b y Z : ℝ) := 2*a*b*y/Z^2
def theta1481 (a : ℝ) := (sqrt (4+(a⁻¹)^2)+a⁻¹-a)/(2*a)

theorem ceiling1481 (N : ℕ) (ha : 0 < a) (hy : 0 < y) :
    let m := pick1481 N a y
    0 < m ∧ (m:ℝ) ≤ 1+a*((N-1:ℕ):ℝ)/y ∧
    (((N-1)/m:ℕ):ℝ) ≤ ((N-1:ℕ):ℝ)/m ∧ ((N-1:ℕ):ℝ)/m ≤ y/a := by
  intro m
  let t := a*((N-1:ℕ):ℝ)/y
  have hp : 0 ≤ t := by unfold t; positivity
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  have hu : t ≤ (m:ℝ) := (Nat.le_ceil t).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨hm,?_,Nat.cast_div_le,?_⟩
  · change ((max 1 ⌈t⌉₊:ℕ):ℝ) ≤ 1+t
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (le_add_of_nonneg_right hp) ((Nat.ceil_lt_add_one hp).le.trans_eq (add_comm _ _))
  · have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    rw [div_le_div_iff₀ hm' ha]
    linarith only [(div_le_iff₀ hy).mp hu]

theorem scale1481 (ha : 0 < a) (hy : 0 < y) (hb : 0 ≤ b) (hu : b ≤ y/a) :
    let Z := sqrt (y^2 + a*b*y)
    0 < Z ∧ Z^2 = y^2+a*b*y ∧ Z^2 ≤ 2*y^2 ∧
    0 ≤ weight1481 a b y Z ∧ weight1481 a b y Z ≤ 1 := by
  intro z
  have hZ : 0 < z := by unfold z; positivity
  have he : z^2 = y^2+a*b*y := sq_sqrt (by positivity)
  have hv := mul_le_mul_of_nonneg_right ((le_div_iff₀ ha).mp hu) hy.le
  refine ⟨hZ,he,by linarith only [hv,he],?_,?_⟩
  · unfold weight1481
    positivity
  · unfold weight1481
    rw [div_le_iff₀ (sq_pos_of_pos hZ)]
    linarith only [hv,he]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pick1481
#print axioms Erdos366.Skeleton.Neutral.weight1481
#print axioms Erdos366.Skeleton.Neutral.theta1481
#print axioms Erdos366.Skeleton.Neutral.ceiling1481
#print axioms Erdos366.Skeleton.Neutral.scale1481
