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
  (R : S.Run T L)

set_option maxHeartbeats 8700000
set_option maxRecDepth 14000

theorem piece420 {W : World L.series} (i : D) (a c : P.Piece i) (j : Fin N)
    {x : W.Val L.R} (hx : W.Typed c.val x)
    (ht : W.At (up (P.level S.h T ⟨i,j.succ,c⟩)) x) :
    W.Has (L.view (focus P i a) .id 0 (R.cap i a))
      (fun k w => R.noiseCoeff i j.succ c k * x k w) := by
  have hh := R.level_nonneg ⟨i,j.succ,c⟩
  by_cases e : c = a
  · subst c
    exact has_mul_auto (R.radial_cap i a) hh (R.val_noiseCoeff i j.succ a)
      (hx.mono (focus P i a).le) ht (fun r _ => (S.curve T i a).listen_cap r j.succ)
  · have he : a.val.Apart c.val :=
      (P.win i).cut.partition_parts.apart a.property c.property
        (fun h => e (Subtype.ext h.symm))
    exact has_auto_apart (hx.map (fun k y => R.noiseCoeff i j.succ c k * y))
      ((ht.cool (b:=up 0) (by simp [hh])).map (fun k y => R.noiseCoeff i j.succ c k * y))
      (focus P i c).le he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.piece420
