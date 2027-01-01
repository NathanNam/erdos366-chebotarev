import SK184Cold
import SK175Law
import SK184PlainBase
import OAI.NumberTheory.Beal.WindowPrice.Recession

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
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  (sys : WindowPrice.System E)

theorem plainPure202 : (plain d b t U a l).Pure := by
  rw [splitPlain184,fixedMarkers184]
  refine (Test.all_add _ _ _).mpr ⟨(Test.all_add _ _ _).mpr
    ⟨(fixedTaps184 d b U a l).pure,markerPure175 d a⟩,?_⟩
  simp only [tapsY184,Test.all_sum,Test.all_tap,implies_true]

/-- The only needed place comparison is at the reduced tops. Both
tests have the same fixed taps and marker windows. -/
theorem reduced202 (v : FinPlace E) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (Y : Test E (first d a).env)
    (hs : ∀ Z : ScaledModel v a.κ₀,
        (Y.scale z).read Z ≤ ((plain d b t U a l).scale z).read Z) :
    (sys.W v a.κ₀).cost (plain184 d b U a l + Y) -
      sys.C.cost (plain184 d b U a l + Y) ≤
      z * (sys.C.cost (plain d b t U a l) - sys.C.cost (plain184 d b U a l + Y)) := by
  let T := plain184 d b U a l + Y
  have hp : ((plain d b t U a l).scale z).Pure := by
    rw [Test.Pure,Test.all_scale]
    exact plainPure202 d b t U a l
  have hread : (sys.W v a.κ₀).cost (T.scale z) ≤ (sys.W v a.κ₀).cost
      ((plain d b t U a l).scale z) := by
    refine (sys.W_transfer v a.pos).cost_le fun Z => ?_
    unfold T
    rw [map_add,Test.read_add]
    refine sup_le ?_ (hs Z)
    rw [splitPlain184,map_add,Test.read_add]
    exact le_sup_left
  have hw := hread.trans (sys.dom v a.pos hp)
  rw [sys.C_scale_nonneg hz.1] at hw
  change (sys.W v a.κ₀).cost T - sys.C.cost T ≤ z * (_ - sys.C.cost T)
  linarith only [hw,sys.recession_scale v a.pos hz.2 T]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.plainPure202
#print axioms Erdos366.Skeleton.Neutral.reduced202
