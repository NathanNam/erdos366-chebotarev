import SK212Deduct
import SK212Letters
import SK212Gamma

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


set_option maxHeartbeats 680000
open Global366.GainLink.Packet
variable {C : Type} [Fintype C] {I : Type} [Fintype I]
  (D : Mesh) (m : ℕ) (q : C → Profile I)
  (M : Matrix (Fin (Fintype.card C)) C (𝓞 E))

omit [IsGalois ℚ E] [NumberField E] in
theorem markCount212 (hm : Function.Bijective M.mulVec) (v : C → ℕ) (k : ℕ) :
    (pivots (marked185 M (fun i => k ≤ v i))).card =
      (Finset.univ.filter (fun i => k ≤ v i)).card := by
  refine (markedCard212 M hm (fun i => k ≤ v i)).trans ?_
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

omit [IsGalois ℚ E] [NumberField E] in
theorem total212 (hq : ∀ i, D.Step (q i)) (hl : ∀ i g u, q i g u ≤ m)
    (hm : Function.Bijective M.mulVec) :
    (∑ j, discount212 D m q M j) = ∑ i, B (q i) := by
  simp_rw [fun i => logMass_mid (hq i)]
  unfold discount212
  rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset C))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset C))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  let t := (D.z l.val + D.z (l.val+1))/2
  let c := Real.log (D.z (l.val+1) / D.z l.val)
  refine Eq.trans ?_ (layers212 m (fun i => q i g t) (fun i => hl i g t) c)
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (pivotSum212 _ c).trans
    (congrArg (fun k : ℕ => (k : ℝ) * c)
      (markCount212 M hm (fun i => q i g t) (a.val+1)))

/-- Row corrections in a full alphabet, using a chosen enumeration
to identify output indices with the letters of the tensor. -/
def weight212 (e : C ≃ Fin (Fintype.card C)) (Z : Finset C) (D₀ : ℝ) (i : C) : ℝ :=
  gamma M (growth212 E q Z D₀) (· < ·) (e i) - discount212 D m q M (e i)

omit [IsGalois ℚ E] in
theorem balance212 (e : C ≃ Fin (Fintype.card C)) (Z : Finset C) (D₀ : ℝ)
    (hq : ∀ i, D.Step (q i)) (hl : ∀ i g u, q i g u ≤ m)
    (hm : Function.Bijective M.mulVec) :
    ∑ i, weight212 D m q M e Z D₀ i =
      -(Module.finrank ℚ E : ℝ) * D₀ * Z.card := by
  unfold weight212
  rw [Finset.sum_sub_distrib, e.sum_comp, e.sum_comp, total212 D m q M hq hl hm,
    gamma212 M hm (growth212 E q Z D₀) (fun i => Real.exp_pos _),growthSum212]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.markCount212
#print axioms Erdos366.Skeleton.Neutral.total212
#print axioms Erdos366.Skeleton.Neutral.weight212
#print axioms Erdos366.Skeleton.Neutral.balance212
