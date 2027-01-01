import SK266Code
import OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound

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


open WindowPrice
open scoped BigOperators
variable (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
omit [IsGalois ℚ E]
set_option maxHeartbeats 9000000
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

/-- The literal reading at depth t supplies the residue at t. Only the
extra interval up to T is charged for each batch position. -/
theorem prefix267 {m : ℕ} (hm : m ≠ 0) {t T : ℝ} (ht : t ≤ T) :
    ((pieceTap228 d p m T a c).read Z).UB ((pieceTap228 d p 0 t a c).read Z)
      (Asymptotic.const Z.U ((batch G:ℝ) * p.out.mass * Module.finrank ℚ E *
        Real.log m * (T-t))) := by
  have he : (∑ _b : Fin (batch G), Asymptotic.const Z.U
      (p.out.mass * (T-t) * (Module.finrank ℚ E * Real.log m))) =
      Asymptotic.const Z.U ((batch G:ℝ) * p.out.mass * Module.finrank ℚ E *
        Real.log m * (T-t)) := by
    rw [← map_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    congr 1
    ring
  rw [← he]
  simp only [pieceTap228, Test.read_sum, Test.read_tap, Tap.read]
  refine Read.ub_finset_sup fun b _ => ?_
  exact (Read.tapMod_grow (L := Z.series) (c := .full p.out)
    ((p.pkt a c).typed b) ht hm).mono le_rfl
    (Read.tapMod_dvd (c := .full p.out) ((p.pkt a c).typed b) (dvd_zero m))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prefix267
