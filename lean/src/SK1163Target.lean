import SK1162End
import OAI.NumberTheory.Beal.Bose.SeedTest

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

/-- Prices 7887–7888. Natural logarithms. -/
def entropy1163 (x : ℝ) : ℝ := -x * log x - (1-x)*log (1-x)

/-- The source increment. Both endpoints are literal, the alphabet
retains the duplicate, and this leg sends all nonnegative powers. -/
def increment1163 (T b : ℝ) (u : B) : ℝ :=
  let X := letters996 P₀ b
  let env := Env.atom I X
  let base := Body.tap L.lab (up (-T)) (id : X → X)
  let send := Leg.power L.lab (fun z : X => u * σ (symbol996 P₀ b A z))
  (base + send.atSite (up T)).cost env - base.cost env

/-- Prices 7802, in the rescaled radial variable. -/
def capacity1163 (T D b : ℝ) : ℝ :=
  ∫ r, max (2*T - D/r) 0 ∂L.μ I b

/-- Full finite and final assertions of Prices 11.6, lem:J2, lines
7883–7895. The systems and even the multipliers may vary with b. -/
def prices1163 : Prop :=
  ∀ {A B : Type} [Field A] [CharZero A] [IsAlgClosed A] [Field B] [CharZero B]
    (P : Finset Nat.Primes) (p : Nat.Primes), p ∈ P →
  ∀ (I : Sector) (σ : A →+* B) (T D : ℝ), 0 < T → 0 < D →
  (∀ (b : ℝ), 0 < b → ∀ (L : LocalModel B p) (u : B), L.av u = exp (-(D/b)) →
    let m := (size995 p b : ℝ)
    let gap := capacity1163 L I T D b - increment1163 L I σ P T b u
    0 ≤ gap ∧ gap ≤ boseCost (2*T) (m*D/b) + 2*T*I.mass*entropy1163 (1/m)) ∧
  (∀ {J : Type} (U : Ultrafilter J) (b : J → ℝ), (∀ j, 0 < b j) →
    Tendsto b U atTop → ∀ (L : J → LocalModel B p) (u : J → B),
    (∀ j, (L j).av (u j) = exp (-(D/b j))) →
    Asymptotic.mk U (fun j => increment1163 (L j) I σ P T (b j) (u j)) =
      Asymptotic.mk U (fun j => capacity1163 (L j) I T D (b j)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.entropy1163
#print axioms Erdos366.Skeleton.Neutral.increment1163
#print axioms Erdos366.Skeleton.Neutral.capacity1163
#print axioms Erdos366.Skeleton.Neutral.prices1163
