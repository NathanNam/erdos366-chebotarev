import JetIdentities
import RealSum

/-! Real shifts and integration of the high symmetric-power volume.
The rational definition uses a filtration of the full branched target.
Its extension and integral are the ones in the global comparison. -/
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

def rationalVolume (I : RealLocal.Input F K σ d) (n : ℕ) (u : ℝ) (r : ℚ) : ℝ :=
  sInf {v | (branchTable (I.constants.extRows I.model (valid F r) n)).HasVolume
    (fun j => profile p u n j.1) v}

def realVolume (I : RealLocal.Input F K σ d) (n : ℕ) (u : ℝ) : ℝ → ℝ :=
  extendQ (rationalVolume I n u)

theorem rational_eq (I : RealLocal.Input F K σ d) (he : Even n) (hd : max 2 (3*n) ≤ d)
    {u : ℝ} (hu : 1 ≤ u) (r : ℚ) :
    rationalVolume I n u r =
    (I.constants.extRows I.model (valid F r) n).cost 0 (power I.model n (pattern p u)) := by
  let C := I.constants.extRows I.model (valid F r) n
  let L := power I.model n (pattern p u)
  have hc := schedules_compared I.constants I.model he hd hu (valid F r)
  have hw := branch_volume C (profile p u n) L (fun j =>
    (table_count j L instBEqOfDecidableEq instBEqProd).trans (hc.highCount j)) hc.highAttain
  exact IsLeast.csInf_eq (s := {v | (branchTable C).HasVolume (fun j => profile p u n j.1) v})
    ⟨hw,fun _ h => ((branchTable C).volume_unique hw h).le⟩

theorem real_eq (I : RealLocal.Input F K σ d) (he : Even n) (hd : max 2 (3*n) ≤ d)
    {u : ℝ} (hu : 1 ≤ u) :
    realVolume I n u = powerS I.constants I.model n u :=
  congrArg extendQ (funext (rational_eq I he hd hu))

theorem real_continuous (I : RealLocal.Input F K σ d) (he : Even n)
    (hd : max 2 (3*n) ≤ d) {u : ℝ} (hu : 1 ≤ u) :
    Continuous (realVolume I n u) := by
  rw [real_eq I he hd hu]
  exact (listS_lip I.constants I.model _ (fun i =>
    (power_depth I.model he (pattern p u) i).trans ((le_max_right _ _).trans hd))).continuous

def integrand (T : AtPrime p K e n) (u : ℝ) :=
  realVolume (T.rows (T.cell u)) n u (shift p T.weight u)

theorem integrated_eq (T : AtPrime p K e n) (he : Even n) :
    vol p (integrand T) = vol p (Sₙ T.rows T.cell T.weight n) := by
  unfold vol avg
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico ?_
  intro u hu
  change integrand T u / u^2 = Sₙ T.rows T.cell T.weight n u / u^2
  rw [integrand,real_eq _ he le_rfl hu.1]
  rfl

#print axioms rational_eq
#print axioms real_eq
#print axioms real_continuous
#print axioms integrated_eq
end
end Global366.Jet
