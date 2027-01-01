import SK420Single
import SK419End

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

theorem budget420
    (hy : ∀ i, ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (Y i k))
    (c : ∀ i, Fin N → P.Piece i)
    (u : D → Fin N → ∀ k, R.Data k → L.R k)
    (he : ∀ i, ∀ᶠ k in L.U, ∀ x, Y i k x = R.mix i k x +
      ∑ j, R.noiseCoeff i j.succ (c i j) k * u i j k x)
    (ht : ∀ (W : World L.series) (z : W.Val R.Data), W.Sees R.base z → ∀ i j,
      W.Typed (c i j).val (fun k w => u i j k (z k w)) ∧
      W.At (up (P.level S.h T ⟨i,j.succ,c i j⟩)) (fun k w => u i j k (z k w))) :
    (altered419 R Y R.full).cost ≤ (R.pages false).cost + R.noiseBase.cost + R.excess := by
  apply cost419 R Y hy
  intro W z hz i a
  let f : Fin N → W.Val L.R := fun j k w =>
    R.noiseCoeff i j.succ (c i j) k * u i j k (z k w)
  have h : W.Has (L.view (focus P i a) .id 0 (R.cap i a)) (∑ j, f j) :=
    has_sum fun j _ => piece420 R i a (c i j) j (ht W z hz i j).1 (ht W z hz i j).2
  refine h.congr ?_
  filter_upwards [he i] with k hk
  funext w
  simp only [Pi.sub_apply,hk,add_sub_cancel_left,Finset.sum_apply,f]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.budget420
