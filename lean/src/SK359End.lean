import SK359Protect
import SK359Fit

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
set_option maxHeartbeats 1950000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)

open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
local notation "U[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k
local notation "P[" n "," j "," k "]" => Incoming (Supply T n j) (Move E n j) k

variable {hk : 0 < k}
local notation "W[" n "," j "]" => fixedBatch T n j
local notation "F[" n "," j "," h "," X "]" => Batch.Layout (fixedBatch T n j) h X x y n
local notation "V[" n "," j "," k "]" => U[n,j,k] → U[n,j,k] → ℕ

def ordered359 (F : F[n,j,hk,X]) (w : V[n,j,k]) : Prop :=
  ∃ r : Option U[n,j,k] → ℕ, Function.Injective r ∧ ∀ g u, 0 < u →
    Adapted (priorities n r) (mix354 (allowed357 T) w ∘ F.old)
      (fun i => ((W[n,j]).sheet hk).sourceOrders X i g u)
      (monomials U[n,j,k] n x y F.c F.d g).row
      (finalOrders (fun l => sorted343 T W[n,j] l X) n g u)

theorem transfer359 {H η : ℝ} {m : ℕ} (hn : 0 < n) (hj : 0 < j) (hX : 192 ≤ X)
    (F : F[n,j,hk,X]) (w : V[n,j,k]) (hp : protects359 T F w) (ho : ordered359 T F w)
    (hf : fit348 ((W[n,j]).made hk (dyad_bounds (2*n)).1 (enough T n j k) hX F) H m η) :
    ∃ Q : layout345 W[n,j] hk X x y n, fit348 (make345 W[n,j] hk
      (dyad_bounds (2*n)).1 (enough T n j k) hX Q) (size358 E M j k * H) (m+2) η := by
  obtain ⟨r,hr,ha⟩ := ho
  let W := W[n,j]
  let Q : layout345 W hk X x y n := ⟨mix354 (allowed357 T) w ∘ F.old,r,hr,F.c,F.d,F.det,
    independent359 T F w hp,ha⟩
  exact ⟨Q,fit359 T W hk (dyad_bounds (2*n)).1 (enough T n j k) hX F Q
    (allowed357 T) w rfl hp.1 (multiplier358 T hn hj hk) hp.2 hf⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ordered359
#print axioms Erdos366.Skeleton.Neutral.transfer359
