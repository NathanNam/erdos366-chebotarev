import SK168Action
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Read366 TrivSqZeroExt
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5600
variable {p : Nat.Primes} {F : Fontaine p}

/-- A direct reading has the same attainable real outputs after moving
the slope and the common shift together. This direction alone suffices,
since the inverse lift acts on algebraic slopes as well. -/
def CarriesWord (F : Fontaine p) (J : ℂ_[p] → F.A → ℝ → Prop) : Prop :=
  ∀ (A : LiftAction F) {s : ℂ_[p]}, IsAlgebraic ℚ s → ∀ (U : F.A) {z : ℝ},
    J s U z → J (A.g s) (A.e U) z

variable (A : LiftAction F) {s : ℂ_[p]} {J : ℂ_[p] → F.A → ℝ → Prop}

theorem LiftAction.word_outputs (hs : IsAlgebraic ℚ s) (hJ : CarriesWord F J) (U : F.A) :
    J (A.g s) (A.e U) = J s U := by
  funext z
  apply propext
  refine ⟨?_,hJ A hs U⟩
  intro h
  have hg : IsAlgebraic ℚ (A.g s) := hs.algHom A.g.toRingHom.toRatAlgHom
  simpa only [LiftAction.inv, RingEquiv.symm_apply_apply] using hJ A.inv hg (A.e U) h

/-- Reindex the universally quantified shifts by the equivalence on the
Fontaine ring. Equality of output predicates gives the same lower bound
property, including every realizable endpoint of the interval. -/
theorem LiftAction.word_pivots (hs : IsAlgebraic ℚ s) (hJ : CarriesWord F J) (w a b : ℝ) :
    RealPivots F (J (A.g s)) w a b = RealPivots F (J s) w a b := by
  funext L
  apply propext
  unfold RealPivots
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h r hr U ht hu
    specialize h r hr (A.e U) ((A.mem U).mp ht) (by rw [A.shift]; exact A.vexact hu)
    rw [A.word_outputs hs hJ U] at h
    exact h
  · intro h r hr V ht hu
    obtain ⟨U,rfl⟩ := A.e.surjective V
    rw [A.word_outputs hs hJ U]
    apply h r hr U ((A.mem U).mpr ht)
    rw [A.shift] at hu
    simpa only [VExact,A.norm] using hu

/-- Both curves use the very same choice predicate, so equality of
the integrals needs no attainment or integrability assumption. -/
theorem LiftAction.word_cell (hs : IsAlgebraic ℚ s) (hJ : CarriesWord F J) (w a b : ℝ) :
    cell F (J (A.g s)) w a b = cell F (J s) w a b := by
  unfold cell curve
  rw [A.word_pivots hs hJ w a b]

end
end Global366.SlotEnergy

#print axioms Global366.SlotEnergy.CarriesWord
#print axioms Global366.SlotEnergy.LiftAction.word_outputs
#print axioms Global366.SlotEnergy.LiftAction.word_pivots
#print axioms Global366.SlotEnergy.LiftAction.word_cell
