import SK1654End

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


open Erdos366.MixedGate WindowPrice Erdos366.TwoCuts Erdos366.FixedTaps
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
variable {Ω : Type} [Finite Ω] [Nonempty Ω] {A : Env Ω}
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
  (P B F X : Read Z.series (fun _ => A)) {c b : Family Ω} {e : ℝ}
omit [IsGalois ℚ E]

theorem debit1711 (hp : P.Realizes (fun i => b (Z.series.lab i)))
    (hb : B.Realizes (fun i => c (Z.series.lab i)))
    (h : Covers Z A c b e) (hB : B ≤ F) (hX : X ≤ P ⊔ F) :
    (F ⊔ X).cost ≤ F.cost + Asymptotic.const Z.U (e+e) := by
  have h₁ := (abs_le.mp (compare1654 Z P B hp hb h F)).2
  have h₂ := neg_le.mp (abs_le.mp (compare1654 Z P B hp hb h (F ⊔ X))).1
  rw [sup_eq_right.mpr hB] at h₁
  rw [sup_eq_right.mpr (hB.trans le_sup_left),← sup_assoc,sup_eq_left.mpr hX] at h₂
  rw [map_add,← sub_le_iff_le_add']
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  abel

theorem half1711 (hp : P.Realizes (fun i => b (Z.series.lab i)))
    (hb : B.Realizes (fun i => c (Z.series.lab i)))
    (h : Covers Z A c b e) (hB : B ≤ F) (hX : X ≤ P ⊔ F)
    (Y : Read Z.series (fun _ => A)) :
    (1/2 : ℝ) • ((F ⊔ X).cost + Y.cost) ≤
      (1/2 : ℝ) • (F.cost + Y.cost) + Asymptotic.const Z.U e := by
  have ha := debit1711 Z P B F X hp hb h hB hX
  rw [map_add] at ha
  refine (smul_le_smul_of_nonneg_left (add_le_add_left ha Y.cost)
    (by norm_num : (0:ℝ) ≤ 1/2)).trans (le_of_eq ?_)
  rw [add_right_comm,smul_add,smul_add (1/2:ℝ) (Asymptotic.const Z.U e),
    ← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.debit1711
#print axioms Erdos366.Skeleton.Neutral.half1711
