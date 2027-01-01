import IsolateRead
import IsolateEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
open Chain LiftChain
variable {I J : Type} {k : ℕ}

def slice (R : I → Coord n J → ℂ) {v : ℕ} {a : Coord n J → ℕ} {b : I → ℕ}
    (e : Active a v ≃ Active b v) :=
  Matrix.of fun i t : Active a v => R (e i).val t.val

/-- This statement uses only finite incidence, values of orders and complex
coefficients. No mark, reader, embedding or determinant predicate occurs. -/
def Shape (T : Slots K M) (n j k : ℕ) : Prop :=
  ∀ (hk : 0 < k) (X : ℝ), 192 ≤ X → ∀ (g : Aut K) (u : Freq) (v : ℕ), 0 < v →
    let W := fixedBatch T n j
    let b := fun i => W.delivered i g u.val
    let a := finalOrders W.displaced n g u.val
    let p := fun i => (W.sheet hk).sourceOrders X i g u.val
    let q := finalOrders (W.scalar k X) n g u.val
    ∀ (R : Supply T n j → Coord n (Move K n j) → ℂ)
      (e : Active a v ≃ Active b v) (f : Active q v ≃ Active p v),
      Four (slice R e) (slice (expand k R) f)

theorem minor_of_shape {T : Slots K M} (h : Shape T n j k) : MinorLift T n j k := by
  intro hk X hX x y c d _ g u v hv τ R W b a he ht f
  obtain ⟨e⟩ := he
  let Y := fun i => observe x y c d g τ (R i)
  have hf := h hk X hX g u v hv Y e f
  simp_rw [read_expand]
  exact hf.built (ht e)


def AllShapes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (M : ℕ) (T : Slots K M)
    (n j k : ℕ), Even n → 0 < n → 0 < j → 0 < k → Shape T n j k

theorem all_minors (h : AllShapes) : AllMinors := by
  intro F ff nf gf p T n j k he hn hj hk
  exact minor_of_shape (h F p T n j k he hn hj hk)

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets _root_.Global366.Change RealLocal
open OAI.NumberTheory.Transcendence.Arith Read366 Profile366 Fontaine93 Weighted93

theorem from_shape (hc : LengthComparison)
    (ha : ∀ a : ℕ, 2^60 < a → a < 2^456 → SideAt (-(a:ℤ)))
    (hg : AllGrades) (hs : AllShapes) (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_packet hc ha hg (all_minors hs) scan

end Census
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.minor_of_shape
#print axioms Census.all_minors
#print axioms Census.from_shape
