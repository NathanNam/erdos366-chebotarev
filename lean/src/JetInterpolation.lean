import JetReal

/-! Every rational value with any admissible bracket is a genuine
filtration length after normalization. Continuity determines the extension.
The weighted integral on [1,p) is convergent. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} {F : Fontaine p} {S ι : Type} [CommRing S] {m e : ℕ}
open Change
open RealLocal NumberField MeasureTheory
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {σ : Fin e ≃ Fontaine.Branch p K} {n d : ℕ}

theorem real_spec (I : RealLocal.Input F K σ d) (he : Even n) (hd : max 2 (3*n) ≤ d)
    {u : ℝ} (hu : 1 ≤ u) {q : ℚ} (hq : 0 ≤ q) {U : F.A} (hU : RationalShift F q U) :
    (branchTable (I.constants.extRows I.model hU n)).HasVolume
       (fun j => profile p u n j.1) (realVolume I n u q) := by
  let L := power I.model n (pattern p u)
  have hL : ∀ i, L.count i ≤ d :=
    fun i => (power_depth I.model he (pattern p u) i).trans ((le_max_right _ _).trans hd)
  have hc := schedules_compared I.constants I.model he hd hu hU
  rw [real_eq I he hd hu, powerS, listS_spec _ _ _ hL hq hU]
  exact branch_volume _ (profile p u n) L (fun j =>
    (table_count j L instBEqOfDecidableEq instBEqProd).trans (hc.highCount j)) hc.highAttain

theorem real_unique (I : RealLocal.Input F K σ d) (he : Even n) (hd : max 2 (3*n) ≤ d)
    {u : ℝ} (hu : 1 ≤ u) (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ r : ℚ, (branchTable (I.constants.extRows I.model (valid F r) n)).HasVolume
      (fun j => profile p u n j.1) (f r)) :
    realVolume I n u = f := by
  refine extendQ_eq hf ?_
  intro r
  let C := I.constants.extRows I.model (valid F r) n
  let L := power I.model n (pattern p u)
  have hc := schedules_compared I.constants I.model he hd hu (valid F r)
  rw [rational_eq I he hd hu]
  exact (branchTable C).volume_unique (h r) (branch_volume C (profile p u n) L (fun j =>
    (table_count j L instBEqOfDecidableEq instBEqProd).trans (hc.highCount j)) hc.highAttain)

theorem integrand_good (T : AtPrime p K e n) (he : Even n) : RealLocal.Good p (integrand T) := by
  have h := (all_good T.rows T.cell T.weight T.meas he le_rfl).2.2.2
  unfold RealLocal.Good IntegrableOn at h ⊢
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
  rw [integrand,real_eq _ he le_rfl hu.1]
  rfl

#print axioms real_spec
#print axioms real_unique
#print axioms integrand_good
end
end Global366.Jet
