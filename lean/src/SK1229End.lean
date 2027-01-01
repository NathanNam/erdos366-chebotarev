import SK1228End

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


open Real Finset LocalModel Profile Sensor Asymptotic ScaledModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 18000000
set_option maxRecDepth 62000

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (I : Sector)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World
open ProbeCalculus.Internal.Ctx WindowPrice.Mux.Schedule.Run
variable {p : Finset Sector} (a : ↥p → ℝ) (d : ℝ) (t : Curve 0)
    {I : Sector} (hp : I.Partition p) (u : ∀ k, M.R k)
    {X D : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    {A₀ : ∀ k, Env (X k)} {Γ : ProbeCalculus.Internal.Ctx M.series D}
    {p₀ : ∀ k, D k → X k}


open MeasureTheory

def nominal1229 {B' : Type} [Field B'] [CharZero B'] {q₀ : Nat.Primes}
    (L : LocalModel B' q₀) (b S : ℝ) (B : Band) (h : ↥p → ℝ) : ℝ :=
  (∑ j : ↥p, (Env.atom j.val (letters996 P₀ b)).drift (up (h j + S))) +
  ∑ j : ↥p, ∫ r, lidCost1196 (S^2) S (h j) B.lo B.hi 0 0 0 r ∂L.μ j.val b

theorem silent1229 (H S A' B' q : ℝ) :
    (base1163 I P₀ M (terminal1201 H S A' B' q)).cost = 0 := by
  rw [base1163, Read.pi_cost]
  simp only [terminal1201, Read.raise_bot (le_refl (0 : ℝ)), up_zero, Read.tap_zero,
    Read.cost_bot, Finset.sum_const_zero]

theorem accounting1229 (S : ℝ) (B : Band) (h : ↥p → ℝ)
    (ha : ∀ j, 0 ≤ h j + S) :
    outer M.u (LocalModel.U M.B) (Asymptotic.mk M.u
      (fun m => nominal1229 P₀ (M.lab m) (M.b m) S B h)) =
      (seeds1203 P₀ M (fun j => h j + S)).cost + debit1214 M S B h := by
  rw [outer_mk, seeds1203, Read.pi_cost]
  simp only [nominal1229, Asymptotic.mk_add, Asymptotic.mk_sum, Read.raise_bot (ha _),
    Read.cost_tap_drift (ha _), debit1214, toll]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.nominal1229
#print axioms Erdos366.Skeleton.Neutral.silent1229
#print axioms Erdos366.Skeleton.Neutral.accounting1229
