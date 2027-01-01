import SK1163Joint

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


open Finset Real LocalModel LocalModel.BoseImpl Seed ProbeCalculus Profile
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 9000000
set_option maxRecDepth 60000
variable {B A : Type} [Field B] [CharZero B] [Field A] [CharZero A] [IsAlgClosed A]
    {p : Nat.Primes} (L : LocalModel B p) (I : Sector) (σ : A →+* B)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World
variable {N : ℕ} (c : Sensor.Curve N)

theorem typed1163 : ∀ᶠ k in M.U, (atom1163 I P₀ M k).Typed I (val1163 P₀ M ι₀ k) :=
  .of_forall fun _ => Env.typed_atom

/-- Price of all supplementary readings, even after attaching the mix. -/
theorem extra1163 (hc : c.Valid) :
    (channels1163 I P₀ M ι₀ c c.comp).UB (base1163 I P₀ M c)
      (∑ j, toll M I (listen (c.level j) (c.slope j) (c.comp j))) := by
  refine Read.ub_finset_sup fun j _ => ?_
  refine Read.UB.comap (.of_forall fun _ _ _ _ h => h j) ?_
  let p : Probe M.series I M.R := .tap 0
  have ht := typed1163 I P₀ M ι₀
  have hr := radial_listen (hc.level j) (hc.slope j) (hc.radial_comp j)
  have h := Probe.ub_raise_read
    (M.win I .id 0 (listen (c.level j) (c.slope j) (c.comp j))) p ht (hc.level j)
  unfold p at h
  rw [Probe.read_tap ht, Read.tap_zero,
    Probe.defect_tap_right (M.tap_le_win_zero hr),Probe.cap_zero,len_win _ _ hr] at h
  exact h



end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.typed1163
#print axioms Erdos366.Skeleton.Neutral.extra1163
