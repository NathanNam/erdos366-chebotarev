import SK360Expand
import SK359Protect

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open Interlace Station LiftChain
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {M j k b : ℕ}

variable {X : ℝ} (T : Slots E M)
local notation "W[" n "," j "]" => fixedBatch T n j
local notation "F[" n "," j "," h "," X "]" => Batch.Layout (fixedBatch T n j) h X x y n
local notation "U[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k
local notation "V[" n "," j "," k "]" => U[n,j,k] → U[n,j,k] → ℕ

theorem supply360 (hy : y ≠ 0) (hn : 0 < n) (he : Even n) (hj : 0 < j)
    (hk : 0 < k) :
    ∃ C : Certified T x y n j, ∀ X : ℝ, ∀ hX : 192 ≤ X,
      ∀ᶠ l in atTop, ∃ (F : F[n,j,hk,X]) (w : V[n,j,k]), expands360 T (C.F l) F ∧
        fit348 ((W[n,j]).made hk (dyad_bounds (2*n)).1 (enough T n j k) hX F)
          (height360 E j k) 1 (1/2000) ∧ protects359 T F w ∧
        ∀ g u, 0 < u → ∀ b, 0 < b →
          LinearIndependent E (atLevel (fun i => ((W[n,j]).sheet hk).sourceOrders X i g u)
            (mix354 (allowed357 T) w ∘ F.old) b) := by
  let σ : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨C⟩ := certify_mark T x y hy σ (canonical (Aut E)) he hn hj
  refine ⟨C,?_⟩
  intro Z hZ
  filter_upwards [actual360 T C hn he hj hk hZ] with l hl
  obtain ⟨F,hG,hfit⟩ := hl
  obtain ⟨w,hw⟩ := protective359 T hn F
  exact ⟨F,w,hG,hfit,hw,independent359 T F w hw⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supply360
