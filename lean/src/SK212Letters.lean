import SK212Mass
import SK185Marked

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


open Global366.GainLink.Packet
variable {C : Type} [Fintype C] {I : Type} [Fintype I]

/-- The finite-mesh integral of the pivot orders for an arbitrary
alphabet. Copies are separate indices of C and may have equal profiles. -/
def discount212 (D : Mesh) (m : ℕ) (q : C → Profile I)
    (M : Matrix (Fin (Fintype.card C)) C (𝓞 E)) (j : Fin (Fintype.card C)) : ℝ :=
  ∑ g, ∑ l : Fin D.N,
    let x := D.z l.val
    let y := D.z (l.val+1)
    ∑ a : Fin m, if j ∈ pivots (marked185 M (fun i => a.val+1 ≤ q i g ((x+y)/2)))
      then Real.log (y/x) else 0

/-- Logarithmic column growth before the reserve adjustment comes
from the same profile as the layer count, even with repeated labels. -/
def growth212 (E : Type) [Field E] [NumberField E] (q : C → Profile I) (Z : Finset C)
    (D₀ : ℝ) (i : C) : ℝ :=
  Real.exp (B (q i) / Module.finrank ℚ E + if i ∈ Z then -D₀ else 0)

omit [IsGalois ℚ E] in
theorem growthSum212 (E : Type) [Field E] [NumberField E] (q : C → Profile I)
    (Z : Finset C) (D₀ : ℝ) :
    (Module.finrank ℚ E:ℝ) * (∑ i, Real.log (growth212 E q Z D₀ i)) =
      (∑ i, B (q i)) - (Module.finrank ℚ E:ℝ) * D₀ * Z.card := by
  have he : (Module.finrank ℚ E:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  simp only [growth212,Real.log_exp,Finset.sum_add_distrib,Finset.sum_ite_mem_eq,
    Finset.sum_const,nsmul_eq_mul,← Finset.sum_div]
  rw [mul_add,mul_div_cancel₀ _ he]
  ring

theorem layers212 (m : ℕ) (v : C → ℕ) (h : ∀ i, v i ≤ m) (b : ℝ) :
    (∑ a : Fin m, ((Finset.univ.filter (fun i => a.val+1 ≤ v i)).card:ℝ) * b)
      = ∑ i, (v i : ℝ) * b := by
  simp_rw [← weighted212 _ _ (h _) b]
  rw [Finset.sum_comm (s := (Finset.univ : Finset C))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.discount212
#print axioms Erdos366.Skeleton.Neutral.growth212
#print axioms Erdos366.Skeleton.Neutral.growthSum212
#print axioms Erdos366.Skeleton.Neutral.layers212
