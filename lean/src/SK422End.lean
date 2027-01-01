import SK422Rows
import SK421End
import SK420End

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
  (Y : D → ∀ k, R.Data k → L.R k)
set_option maxHeartbeats 8700000
set_option maxRecDepth 14000

open WindowPrice.Mux
variable (f : D → ∀ m : L.I, P.Assign (R.b m) → L.B)
  (Z : D → ∀ k, R.Data k → L.B)

theorem compare422 [Profiles] [Bose] [Costs]
    (hy : ∀ i, ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (Y i k))
    (hz : ∀ i, ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (Z i k) ∧
      ∀ x, Z i k x ∈ (L.lab k.1).S k.2 ∧ L.red k (Z i k x) = Y i k x ∧
        R.gauge i k.1 * Z i k x = f i k.1 x)
    (c : ∀ i, Fin N → P.Piece i)
    (u : D → Fin N → ∀ k, R.Data k → L.R k)
    (he : ∀ i, ∀ᶠ k in L.U, ∀ x, Y i k x = R.mix i k x +
      ∑ j, R.noiseCoeff i j.succ (c i j) k * u i j k x)
    (ht : ∀ (W : World L.series) (z : W.Val R.Data), W.Sees R.base z → ∀ i j,
      W.Typed (c i j).val (fun k w => u i j k (z k w)) ∧
      W.At (up (P.level S.h T ⟨i,j.succ,c i j⟩)) (fun k w => u i j k (z k w))) :
    paid421 R f ≤ R.raw + (const L.u (S.error T false) + const L.u (S.error T true)) := by
  rw [← outer_le (v := LocalModel.U L.B), map_add, map_add, outer_const, outer_const,
    ← total421 R Y f Z hy hz, ← R.cost_full]
  exact account422 R _ (budget420 R Y hy c u he ht)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.compare422
