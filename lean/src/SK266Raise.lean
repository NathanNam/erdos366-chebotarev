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


/-- A high reading of the first component is already available. Charge
only the missing finite component over the interval of additional depth. -/
theorem raise266 {ι : Type} {u : Ultrafilter ι} (L : Series u)
    {X B Q K : Type} [Finite X] [Nonempty X] [Finite K] [Nonempty K]
    {A : Env X} {J : Sector} (g : X → Q) (hg : A.Typed J g)
    (f : Q → B) (h : Q → K) (hi : ∀ x y, f x = f y → h x = h y → x = y)
    {a b : ℝ} (hab : a ≤ b) :
    (Read.tap (up b) (fun _ => g) : Read L (fun _ => A)).UB
      (Read.tap (up a) (fun _ => g) ⊔ Read.tap (up b) (fun _ x => f (g x)))
      (Asymptotic.const u (J.mass * (b-a) * Real.log (Nat.card K))) := by
  have hw : A.Typed J (h ∘ g) := fun _ _ hh => congrArg h (hg hh)
  have ht := Read.tap_ub (L := L) (A := fun _ => A)
    (f := fun _ => h ∘ g) (up b) (up a) (.of_forall fun _ => hw)
  simp only [temp_up, max_eq_left (sub_nonneg.mpr hab), Sector.width_const,
    Asymptotic.mk_const] at ht
  refine ((ht.sup_right (Read.tap (up b) (fun _ x => f (g x)))).mono ?_ ?_).weaken ?_
  · refine Read.le_iff.mpr fun W z hz => ?_
    rw [World.sees_sup, World.sees_tap, World.sees_tap] at hz
    refine World.sees_tap.mpr ⟨hz.1.1, (hz.2.2.pair hz.1.2).of_factors ?_⟩
    exact .of_forall fun _ _ _ hxy => hi _ _ (Prod.mk.inj hxy).1 (Prod.mk.inj hxy).2
  · refine sup_le_sup (Read.le_iff.mpr fun W z hz => ?_) le_rfl
    rw [World.sees_tap] at hz
    exact World.sees_tap.mpr ⟨hz.1, hz.2.map (fun _ => h)⟩
  · refine Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg J.mass_pos.le (sub_nonneg.mpr hab)))
    have hp : (0 : ℝ) < (Set.range (h ∘ g)).ncard := by
      exact_mod_cast (Set.ncard_pos (Set.finite_range _)).mpr (Set.range_nonempty _)
    exact Real.strictMonoOn_log.monotoneOn hp
      (show (0 : ℝ) < Nat.card K from Nat.cast_pos.mpr Nat.card_pos)
      (Nat.cast_le.mpr (Set.ncard_le_card _))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raise266
