import SK638End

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


open Matrix Erdos366.Change Erdos366.Hermite
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "H" => Matrix ι ι ℂ

set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

open Finset
open scoped BigOperators
variable {N : ℕ} {ω : ℂ}

theorem vanish639 (hw : IsPrimitiveRoot ω N) (j : ℕ) (hj : j ≠ 0) (hlt : j < N) (a : ℂ) :
    (∑ t : Fin N, (ω^t.val)^j * a) = 0 := by
  rw [← Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun k => (ω^k)^j),mode209 hw hj hlt,zero_mul]

theorem expansion639 (X C : H) (W h : ι → ℂ) (j : ℕ) (z : ℂ) :
    let B := block638 X C j
    let v := X *ᵥ star h
    mode638 X C W h j z =
      z^(2*j)*(h ⬝ᵥ B *ᵥ h) +
      z^(2*j+1)*((h ⬝ᵥ B *ᵥ W)+(W ⬝ᵥ B *ᵥ h)) +
      z^(2*j+2)*((h ⬝ᵥ B *ᵥ v)+(v ⬝ᵥ B *ᵥ h)+(W ⬝ᵥ B *ᵥ W)) +
      z^(2*j+3)*((v ⬝ᵥ B *ᵥ W)+(W ⬝ᵥ B *ᵥ v)) +
      z^(2*j+4)*(v ⬝ᵥ B *ᵥ v) := by
  simp only [mode638,shift,smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,pow_add]
  ring

theorem modes639 (hw : IsPrimitiveRoot ω N) (X C : H) (W h : ι → ℂ)
    (j : ℕ) (hj : 2*j+4 < N) :
    (∑ t : Fin N, mode638 X C W h j (ω^t.val)) =
      if j = 0 then (N:ℂ)*(h ⬝ᵥ C *ᵥ h) else 0 := by
  simp only [expansion639,Finset.sum_add_distrib]
  rw [vanish639 hw (2*j+4) (by omega) hj,
      vanish639 hw (2*j+3) (by omega) (by omega),
      vanish639 hw (2*j+2) (by omega) (by omega),
      vanish639 hw (2*j+1) (by omega) (by omega)]
  by_cases hz : j = 0
  · subst j
    simp [block638]
  · simp [hz,vanish639 hw (2*j) (by omega) (by omega)]

omit [DecidableEq ι] in
theorem linear639 (hw : IsPrimitiveRoot ω N) (hn : 2 < N) (X : H) (W h : ι → ℂ) :
    (∑ t : Fin N, star h ⬝ᵥ ((ω^t.val) • W + (ω^t.val) • W + h +
        ((ω^t.val)^2 • X) *ᵥ star h)) = (N:ℂ) * (star h ⬝ᵥ h) := by
  have ht := vanish639 hw 1 (by decide) (by omega) (star h ⬝ᵥ W)
  simp only [pow_one] at ht
  simp only [smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,Finset.sum_add_distrib]
  rw [ht,vanish639 hw 2 (by decide) hn]
  simp


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.vanish639
#print axioms Erdos366.Skeleton.Neutral.expansion639
#print axioms Erdos366.Skeleton.Neutral.modes639
#print axioms Erdos366.Skeleton.Neutral.linear639
