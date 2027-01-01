import SK343End
import SK326End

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


open Global366.SymStep Global366.RealLocal Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Station
open Finset
set_option maxHeartbeats 2700000
variable {M k r j m a z : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {T : Slots E M} {C B H V η : ℝ} {Y : ℕ → ℝ} {X : ℝ}
    (W : Batch T I J (copies r))

omit [IsGalois ℚ E] [Fintype I] [Fintype J] in
theorem step345 {D : Mesh} (h : ∀ A : Station E M, A.T = T → A.Supports D X)
    (s : Remaining I J k) : D.Step (sorted343 T W s X) := by
  rcases s with ⟨b,l⟩
  have hs := h (W.site b) (W.site_label _)
  let R := pull343 (W.job b) (anchor343 T)
  cases l with
  | none =>
    simp only [sorted343,rows,Option.elim]
    exact hs.extn_step R.b
  | some i =>
    simp only [sorted343,rows,Option.elim,emitted]
    exact stepPlus (hs.compact _ ((W.site b).core_step (R.debit k i.val)))
      (hs.extn_step (R.next k (i.val+1)))

abbrev layout345 (hk : 0 < k) (X : ℝ) (x y : E) (n : ℕ) :=
  Plan x y n ((W.sheet hk).sourceOrders X) (fun l : Remaining I J k => sorted343 T W l X)

def make345 (hk : 0 < k) (hr : 0 < r) (hP : 1 ≤ Fintype.card (Incoming I J k))
    (hX : 192 ≤ X) (F : layout345 W hk X x y n) :
    Inputs x y (Incoming I J k) (Remaining I J k) (Leaves r (tailDepth r)) n :=
  (W.sheet hk).inputs hr hP X (Batch.meshAt T X hX)
    (fun i => (Batch.mesh_spec T hX).2.2 _ (W.start_label i))
    (fun l => sorted343 T W l X) (step345 W (Batch.mesh_spec T hX).2.2) F

def seq345 (hk : 0 < k) (hr : 0 < r) (hP : 1 ≤ Fintype.card (Incoming I J k))
    (hY : ∀ l, 192 ≤ Y l) (F : ∀ l, layout345 W hk (Y l) x y n) (l : ℕ) :=
  make345 W hk hr hP (hY l) (F l)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.step345
#print axioms Erdos366.Skeleton.Neutral.layout345
#print axioms Erdos366.Skeleton.Neutral.make345
#print axioms Erdos366.Skeleton.Neutral.seq345
