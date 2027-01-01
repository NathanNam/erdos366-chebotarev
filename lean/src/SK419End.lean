import SK419Cap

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

variable [Profiles] [Bose]

theorem residual419
    (hy : ∀ i, ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (Y i k)) :
    (altered419 R Y R.full).UB (altered419 R Y R.cap) R.excess := by
  refine Read.UB.sup_left (Read.ub_finset_sup fun i _ => Read.ub_finset_sup fun a _ => ?_) _
  exact (Probe.read_ub (hy i) _ _).weaken
    (toll_resid L (focus P i a) (R.ok.curve i a)).le

theorem cost419
    (hy : ∀ i, ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (Y i k))
    (h : ∀ (W : World L.series) (z : W.Val R.Data), W.Sees R.base z → ∀ i a,
      W.Has (L.view (focus P i a) .id 0 (R.cap i a))
        ((fun k w => Y i k (z k w)) - (fun k w => R.mix i k (z k w)))) :
    (altered419 R Y R.full).cost ≤ (R.pages false).cost + R.noiseBase.cost + R.excess := by
  rw [← Read.prod_cost]
  exact (residual419 R Y hy).cost.trans (add_le_add
    (Read.cost_mono ((cap419 R Y hy h).trans R.cap_upper)) le_rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residual419
#print axioms Erdos366.Skeleton.Neutral.cost419
