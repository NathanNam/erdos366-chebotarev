import SK289Quote
import OAI.NumberTheory.Beal.Sensor.Account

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


open WindowPrice Sensor Profile Asymptotic
open OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open OAI.NumberTheory.Beal.ProbeCalculus.World
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : WindowPrice.Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : WindowPrice.Mux.Schedule P v κ} {T : ℝ}
  (R : S.Run T L) [Fintype J] [Fintype D] [Finite X] [Nonempty X]

set_option maxHeartbeats 8700000
set_option maxRecDepth 14000

theorem rows422 {G : Type} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
    {p q b c δ ε x y n e : G}
    (hp : p - b - c ≤ δ) (hq : -ε ≤ q - b - c)
    (hx : x ≤ p + n + e) (hy : q + n + e ≤ y) :
    x ≤ y + (δ + ε) := by
  have h : p - q ≤ δ + ε := by
    calc
      p - q = (p - b - c) + -(q - b - c) := by abel
      _ ≤ δ + ε := add_le_add hp (by simpa only [neg_neg] using neg_le_neg hq)
  calc
    x ≤ p + n + e := hx
    _ ≤ (δ + ε + q) + n + e := add_le_add (add_le_add (sub_le_iff_le_add.mp h) le_rfl) le_rfl
    _ = q + n + e + (δ + ε) := by abel
    _ ≤ y + (δ + ε) := add_le_add hy le_rfl

theorem account422 [Profiles] [Bose] [Costs] (p : Asymptotic L.U)
    (hp : p ≤ (R.pages false).cost + R.noiseBase.cost + R.excess) :
    p ≤ (R.transcript R.full).cost +
        (const L.U (S.error T false) + const L.U (S.error T true)) :=
  rows422 (abs_le.mp (R.pages_cost false)).2 (abs_le.mp (R.pages_cost true)).1 hp R.cost_lower

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rows422
#print axioms Erdos366.Skeleton.Neutral.account422
