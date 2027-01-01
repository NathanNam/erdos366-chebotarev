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
  (Y : D → ∀ k, R.Data k → L.R k)
set_option maxHeartbeats 8700000
set_option maxRecDepth 14000

def altered419 (f : ∀ i, P.Piece i → ℝ → ℝ) : Read L.series R.env :=
  R.base ⊔ Finset.univ.sup fun i => Finset.univ.sup fun a =>
    (L.view (focus P i a) .id 0 (f i a)).read (Y i)

theorem cap419
    (hy : ∀ i, ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (Y i k))
    (h : ∀ (W : World L.series) (z : W.Val R.Data), W.Sees R.base z → ∀ i a,
      W.Has (L.view (focus P i a) .id 0 (R.cap i a))
        ((fun k w => Y i k (z k w)) - (fun k w => R.mix i k (z k w)))) :
    altered419 R Y R.cap ≤ R.transcript R.cap := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨hb,hu⟩ := sees_sup.mp hz
  refine sees_sup.mpr ⟨hb,sees_finset_sup.mpr ⟨hb.assigns,fun i hi =>
    sees_finset_sup.mpr ⟨hb.assigns,fun a ha => ?_⟩⟩⟩
  have hs := (sees_finset_sup.mp hu).2 i hi
  have ht := (sees_finset_sup.mp hs).2 a ha
  have hm := (sees_read (R.mix_typed i)).mp ht
  refine (sees_read (hy i)).mpr ⟨hb.assigns,?_⟩
  simpa only [sub_add_cancel] using (h W z hb i a).add hm.2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.altered419
#print axioms Erdos366.Skeleton.Neutral.cap419
