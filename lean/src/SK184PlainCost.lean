import SK184PlainBase
import SK184OrbitTotal
import OAI.NumberTheory.Beal.WindowPrice.Price

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
open WindowPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

attribute [local instance] Erdos366.Columns.library_profiles
variable [IsGalois ℚ E] (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
    (sys : WindowPrice.System E)

/-- Restoring every actual primed y tap has the stated joint cost.
The same place works for all lists and arbitrary additional readings.
The cover can differ for each tap and each conjugate. -/
theorem restore184 {M : ℝ} (hg : gaps d b M t) (hf : ∀ i, 0 ≤ a.floor i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ {v : FinPlace E}, v.abv (discr E) = 1 →
      R ≤ Real.log v.resPrime.val → ∀ T : Test E (first d a).env, plain184 d b U a l ≤ T →
      (∀ j : tapIndex184 d a, ∃ (m : ℕ) (D : Gal(E/ℚ) → Fin m → Band),
        (∀ σ, CoversOrbit184 v.resPrime (Nat.card (Gal(E/ℚ))) (D σ)) ∧
        ∀ Z : ScaledModel sys.v₀ 0,
          HasWindows184 (ι := fun _ => Fin m) (cut184 d a j) Z D
            (topY184 d t a j) (signalY184 d a j) T) →
      sys.C.cost (plain d b t U a l) - sys.C.cost T ≤ ε / Real.log v.resPrime.val := by
  obtain ⟨R,hR⟩ := orbitTotal184 sys (cut184 d a) (signalY184 d a) (topY184 d t a)
    (typedY184 d a) (fun j => (positiveTop184 d t a b hg hf j).le) hε
  refine ⟨R,fun {v} hu hv T hbase hw => ?_⟩
  rw [splitPlain184, sub_le_iff_le_add']
  exact (sys.C_transfer.cost_mono
    (add_le_add hbase (le_refl (tapsY184 d t a)))).trans (hR hu hv T hw)

/-- The comparison target for the discounted heights uses the same
fixed summand. The decrease acts only on the y-coordinates. -/
theorem splitLower184 : lower d b t U a l =
    fixed184 d b U a l + (first d a).markers +
      tapsY184 d (fun i => t i - ShortRows.delta d i) a := by
  rw [← fixedMarkers184,← splitPlain184]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.restore184
#print axioms Erdos366.Skeleton.Neutral.splitLower184
