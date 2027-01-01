import SK359Free
import SK357End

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station Finset
set_option maxHeartbeats 7500000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)

open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
local notation "U[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k
local notation "P[" n "," j "," k "]" => Incoming (Supply T n j) (Move E n j) k

variable {hk : 0 < k}
local notation "W[" n "," j "]" => fixedBatch T n j
local notation "F[" n "," j "," h "," X "]" => Batch.Layout (fixedBatch T n j) h X x y n
local notation "V[" n "," j "," k "]" => U[n,j,k] → U[n,j,k] → ℕ

def protects359 (F : F[n,j,hk,X]) (w : V[n,j,k]) : Prop :=
  let W := W[n,j]
  let Y := W.sheet hk
  let f := W.scalar k X
  let f' := fun l : U[n,j,k] => sorted343 T W l X
  (∀ b i, w b i ≤ 2 * rate353 E M * n) ∧
    ∀ g (τ : E →ₐ[ℚ] ℂ) u, 0 < u → ∀ b < univ.sup (fun i => Y.sourceOrders X i g u),
    ∀ (e : Pairing (fun i => Y.sourceOrders X i g u) (finalOrders f n g u) (b+1))
      (e' : Pairing (fun i => Y.sourceOrders X i g u) (finalOrders f' n g u) (b+1)),
    ‖τ (rawDet F.old x y F.c F.d g _ _ _ e)‖ ≤
      ‖τ (rawDet (mix354 (allowed357 T) w ∘ F.old) x y F.c F.d g _ _ _ e')‖

omit [IsGalois ℚ E] in
theorem protective359 (hn : 0 < n) (F : F[n,j,hk,X]) :
    ∃ w : V[n,j,k], protects359 T F w :=
  actual357 T hk X hn F

omit [IsGalois ℚ E] in
theorem independent359 (F : F[n,j,hk,X]) (w : V[n,j,k]) (h : protects359 T F w) :
    ∀ g u, 0 < u → ∀ b, 0 < b →
      LinearIndependent E (atLevel (fun i => ((W[n,j]).sheet hk).sourceOrders X i g u)
        (mix354 (allowed357 T) w ∘ F.old) b) := by
  let W := W[n,j]
  let f' := fun l : U[n,j,k] => sorted343 T W l X
  refine compare359 F _ f' ?_ h.2
  intro p u hu b hb
  let r := flip357 T n j k p
  exact (active355 r b (final356 p (W.scalar k X) f' r
    (fun s => permute357 T p s X u) n)).trans (F.rows.basis p u hu b hb).reindex


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.protects359
#print axioms Erdos366.Skeleton.Neutral.protective359
#print axioms Erdos366.Skeleton.Neutral.independent359
