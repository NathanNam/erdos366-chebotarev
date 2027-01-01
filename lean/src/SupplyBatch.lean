import SupplyPattern
import PadSupplyInputs

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K] {M Z k t : ℕ} {X : ℝ}

open Station
abbrev Issued (k : ℕ) := Option (Bool × Line k)
abbrev Incoming (I J : Type) (k : ℕ) := (I × Issued k) ⊕ (J × Fin (2*k))
abbrev Lowering (I J : Type) := (I × Bool) ⊕ J
abbrev Remaining (I J : Type) (k : ℕ) := Lowering I J × Line k

def Ask.issue (R : Ask K Z) (hk : 0 < k) : Issued k → Pattern K Z
  | none => seedPattern K Z
  | some (false,none) => upperPattern R
  | some (true,none) => lowerPattern R
  | some (b,some t) => freshPattern (Z:=Z) (R.surplus b) k hk t.val

/-- I supplies new lines. J absorbs lines displaced from the block. -/
structure Batch (T : Slots K M) (I J : Type) (Z : ℕ) where
  source : I → Station K M
  ask : I → Ask K Z
  sourceT : ∀ i, (source i).T = T
  sink : J → Station K M
  take : J → Request K (2*Z)
  sinkT : ∀ j, (sink j).T = T
  empty : ∀ j a, (take j).b a = 0

namespace Batch
variable {T : Slots K M} {I J : Type} (W : Batch T I J Z)

def site : Lowering I J → Station K M
  | .inl (i,_) => W.source i
  | .inr j => W.sink j

def job : Lowering I J → Request K (2*Z)
  | .inl (i,b) => (W.ask i).surplus b
  | .inr j => W.take j

def scalar (k : ℕ) (X : ℝ) (a : Remaining I J k) : Prof K :=
  (W.site a.1).rows (W.job a.1) k a.2 X

def startSite : Incoming I J k → Station K M
  | .inl (i,_) => W.source i
  | .inr (j,_) => W.sink j

def pattern (hk : 0 < k) : Incoming I J k → Pattern K Z
  | .inl (i,a) => (W.ask i).issue hk a
  | .inr (j,t) => freshPattern (Z:=Z) (W.take j) k hk t.val

theorem site_label (a : Lowering I J) : (W.site a).T = T := by
  cases a with
  | inl a => exact W.sourceT a.1
  | inr j => exact W.sinkT j

theorem start_label (a : Incoming I J k) : (W.startSite a).T = T := by
  cases a with
  | inl a => exact W.sourceT a.1
  | inr a => exact W.sinkT a.1

def sheet {r : ℕ} (V : Batch T I J (copies r)) (hk : 0 < k) :
    Sheet T (Incoming I J k) r where
  station := V.startSite
  same := V.start_label
  q a := (V.pattern hk a).q
  bound a := (V.pattern hk a).bound
  mask a := (V.pattern hk a).mask

theorem row_step {D : Mesh}
    (h : ∀ A : Station K M, A.T = T → A.Supports D X) (a : Remaining I J k) :
    D.Step (W.scalar k X a) := by
  rcases a with ⟨a,b⟩
  have hs := h (W.site a) (W.site_label _)
  cases b with
  | none =>
    simp only [scalar,rows,Option.elim]
    exact hs.extn_step (W.job a).b
  | some i =>
    simp only [scalar,rows,Option.elim,emitted]
    exact stepPlus (hs.compact _ ((W.site a).core_step ((W.job a).debit k i.val)))
      (hs.extn_step ((W.job a).next k (i.val+1)))

end Batch

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Batch.site_label
#print axioms Batch.start_label
#print axioms Batch.row_step
