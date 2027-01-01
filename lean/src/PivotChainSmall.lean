import PivotChainAvailable
import PivotChainColumn
import PivotFourFixed
import PivotActualMatch

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census.Pivot
open Chain
variable {I J : Type} {k v : ℕ}

open LiftChain
set_option maxRecDepth 3400
variable (T : Slots K M)

theorem on_batch {X : ℝ} (hk : 0 < k) (hX : 192 ≤ X) (g : Aut K) (u : ℝ) (v n j : ℕ) :
    let W := fixedBatch T n j
    Nonempty (Cut (fun i => (W.sheet hk).sourceOrders X i g u)
      (fun i => W.delivered i g u) (finalOrders W.displaced n g u)
      (finalOrders (W.scalar k X) n g u) v) :=
  available (fixedBatch T n j) hk hX g u v n

theorem smallest_shape : Shape T 2 1 1 := by
  intro hk X hX g u v _ W b a p o R e f
  obtain ⟨C⟩ := on_batch T hk hX g u.val v 2 1
  exact four_of_order R e f C.p (rowsEquiv C e) (colsEquiv C e f) (fun _ => rfl) (fun _ => rfl)

theorem smallest_full (g : Aut K) :
    ∃ (e : Active (Actual.target T g) 1 ≃ Active (Actual.given T g) 1)
      (f : Active (Actual.outputs T g 192) 1 ≃ Active (Actual.inputs T g 192) 1),
      ∀ R : Supply T 2 1 → Coord 2 (Move K 2 1) → ℂ,
        FourNonempty (slice R e) (slice (expand 1 R) f) := by
  obtain ⟨⟨nf,ng,ni,nh,_⟩,⟨e⟩,⟨f⟩⟩ := Actual.smallest T g
  obtain ⟨C⟩ := on_batch T Nat.zero_lt_one (X:=192) le_rfl g 2 1 2 1
  exact ⟨e,f,fun R => four_nonempty R e f C.p (rowsEquiv C e) (colsEquiv C e f)
    (fun _ => rfl) (fun _ => rfl) nf ng ni nh⟩

end Census.Pivot
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.Pivot.on_batch
#print axioms Census.Pivot.smallest_shape
#print axioms Census.Pivot.smallest_full
