import SK228End
import SK262Advice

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

omit [IsGalois ℚ E] in
/-- A packet's exact coordinate readings supply the entire batch at once. -/
theorem exact266 (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (t : ℝ) :
    Read.tap (up t) (fun _ z b => (p.pkt a c).value b z) ≤
      (pieceTap228 d p 0 t a c).read Z := by
  refine Read.le_iff.mpr fun W z hz => ?_
  rw [pieceTap228, Test.read_sum, World.sees_finset_sup] at hz
  refine World.sees_tap.mpr ⟨hz.1, World.at_pi.mpr fun b => ?_⟩
  have h := ((seesCell Z _ _).mp (hz.2 b (Finset.mem_univ _))).2
  exact h.at_exact h.typed

omit [IsGalois ℚ E] in
/-- Prefix readings supply the vector of residues, including reduction of
the exact observations in the zero modulus case. -/
theorem prefix266 (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (m : ℕ) (t : ℝ) :
    Read.tap (up t) (fun _ z b => modO m ((p.pkt a c).value b z)) ≤
      (pieceTap228 d p m t a c).read Z := by
  refine Read.le_iff.mpr fun W z hz => ?_
  rw [pieceTap228, Test.read_sum, World.sees_finset_sup] at hz
  refine World.sees_tap.mpr ⟨hz.1, World.at_pi.mpr fun b => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · have h := ((seesCell Z _ _).mp (hz.2 b (Finset.mem_univ _))).2
    exact (h.at_exact h.typed).map (fun _ => modO 0)
  · let : NeZero m := ⟨hm⟩
    have h := ((seesCell Z _ _).mp (hz.2 b (Finset.mem_univ _))).2
    exact h.at_mod h.typed

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exact266
#print axioms Erdos366.Skeleton.Neutral.prefix266
