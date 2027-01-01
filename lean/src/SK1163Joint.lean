import SK1163Apply
import OAI.NumberTheory.Beal.Sensor.NoiseCost
import OAI.NumberTheory.Beal.Sensor.Noises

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

def atom1163 (k : M.ι) := Env.atom I (alphabet998 M P₀ k)
def val1163 (k : M.ι) (z : alphabet998 M P₀ k) :=
  M.red k (ι₀ (symbol996 P₀ (M.b k.1) A z))

def base1163 :=
  Read.pi fun j => (Read.raise ⊥ (c.level j) : Read M.series (atom1163 I P₀ M))

def channels1163 (f : Fin (N+1) → ℝ → ℝ) :=
  Read.pi fun j =>
    ((M.win I .id 0 (listen (c.level j) (c.slope j) (f j))).read (val1163 P₀ M ι₀) :
      Read M.series (atom1163 I P₀ M)).raise (c.level j)

/-- Spectral 3759–60. Actual finite product of independent letters, with
the taps at their own levels. The zero floor is the translated floor. -/
theorem separate1163 (hp : v.resPrime ∈ P₀) (hc : c.Valid)
    (ht : ∀ j, c.level j < c.H) :
    (channels1163 I P₀ M ι₀ c (fun _ => c.full)).cost =
      (base1163 I P₀ M c).cost +
        ∑ j, toll M I (listen (c.level j) (c.slope j) c.full) := by
  rw [channels1163, base1163, Read.pi_cost, Read.pi_cost, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hr := radial_listen (hc.level j) (hc.slope j) hc.radial_full
  have hp' := add_pos_of_pos_of_nonneg hc.Q (hc.slope j)
  rw [Read.cost_raise _ (hc.level j), Read.cost_raise _ (hc.level j), Read.cost_bot,
    zero_add, add_comm, ← len_win _ _ hr,
    M.win_congr hr (Radial.hinge 0 (c.H-c.level j) hp') (fun _ h => hc.listen_full h j)]
  exact congrArg (_ + ·) (hinge1163 I P₀ M ι₀ hp (sub_pos.mpr (ht j)) hp').symm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.atom1163
#print axioms Erdos366.Skeleton.Neutral.val1163
#print axioms Erdos366.Skeleton.Neutral.base1163
#print axioms Erdos366.Skeleton.Neutral.channels1163
#print axioms Erdos366.Skeleton.Neutral.separate1163
