import SK1671Lift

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
omit [IsGalois ℚ E]
set_option maxRecDepth 16000
set_option maxHeartbeats 920000
variable (v : FinPlace E)

theorem representatives1671 (sp : Split E v.resPrime.val) (j : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q ≠ 0 ∧ q ≠ v.resPrime.val) :
    ∃ z : joint1671 v j Q → 𝓞 E,
      (∀ y (σ : E →+* ℂ), ‖σ (z y)‖ ≤
        ModO.repConstant (RingOfIntegers.basis E) *
          ((v.resPrime.val:ℝ)^j * ∏ q ∈ Q, (q:ℝ))) ∧
      (∀ r : ℕ, ∀ y g, ∀ h : j ≤ (Tile.place (branch1561 v g)).e * r,
        Tile.project (branch1561 v g) h (modO (v.resPrime.val^r) (z y)) = y.1 g) ∧
      ∀ y, ∀ q : ↥Q, ∀ w : PPlace E q.val, residueMap w.val (z y) = y.2 q w := by
  choose a ha hb using lift1671 v sp j Q (fun q hq => (hQ q hq).2)
  let b := RingOfIntegers.basis E
  let m := v.resPrime.val^j * ∏ q ∈ Q, q
  have hp : (∏ q ∈ Q, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hQ q hq).1)
  let : NeZero m := ⟨mul_ne_zero (pow_ne_zero j v.resPrime.property.ne_zero) hp⟩
  let z := fun y => ModO.rep b (modO m (a y))
  have hz (y) : modO m (z y) = modO m (a y) := ModO.modO_rep b _
  refine ⟨z,?_,?_,?_⟩
  · intro y σ
    have h := ModO.norm_rep_le b (modO m (a y)) σ
    simpa only [m,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod] using h
  · intro r y g h
    have hh := Tile.in_range (branch1561 v g) (le_refl j)
    have he := reduce1671 (show v.resPrime.val^j ∣ m from dvd_mul_right _ _) (hz y)
    rw [Tile.project_mod,← Tile.project_mod (branch1561 v g) hh (z y),he,Tile.project_mod]
    exact ha y g
  · intro y q w
    have hd : w.val.resPrime.val ∣ m := by
      rw [w.property]
      exact dvd_trans (Finset.dvd_prod_of_mem (fun k => k) q.property) (dvd_mul_left _ _)
    exact (reduceAt1671 w.val hd (hz y)).trans (hb y q w)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.representatives1671
