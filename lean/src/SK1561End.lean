import SK1561Lift
import OAI.NumberTheory.Beal.Residue.Norm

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


open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.Action Erdos366
set_option maxRecDepth 16000
variable (v : FinPlace E)

omit [IsGalois ℚ E] in
theorem representatives1561 (sp : Split E v.resPrime.val) (j : ℕ) :
    ∃ z : tuples1561 v j → 𝓞 E,
      (∀ y (σ : E →+* ℂ), ‖σ (z y)‖ ≤
        ModO.repConstant (RingOfIntegers.basis E) * (v.resPrime.val:ℝ)^j) ∧
      ∀ r : ℕ, ∀ y g, ∀ h : j ≤ (Tile.place (branch1561 v g)).e * r,
        Tile.project (branch1561 v g) h (modO (v.resPrime.val^r) (z y)) = y g := by
  choose a ha using lift1561 v sp j
  let b := RingOfIntegers.basis E
  let m := v.resPrime.val^j
  let : NeZero m := ⟨pow_ne_zero j v.resPrime.property.ne_zero⟩
  let z := fun y => ModO.rep b (modO m (a y))
  refine ⟨z,?_,?_⟩
  · intro y σ
    have h := ModO.norm_rep_le b (modO m (a y)) σ
    simpa only [m,Nat.cast_pow] using h
  intro r y g h
  have hh := Tile.in_range (branch1561 v g) (le_refl j)
  rw [Tile.project_mod,← Tile.project_mod (branch1561 v g) hh (z y)]
  unfold z m
  rw [ModO.modO_rep,Tile.project_mod]
  exact ha y g

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.representatives1561
