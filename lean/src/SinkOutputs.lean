import SinkLayers
import SinkSort

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {k t : ℕ}

namespace Station
variable {cap : ℕ} (A : Station K M) (R : Request K cap) {X : ℝ}

/-- None is the last minimum. The other 2k outputs are the successive maxima. -/
abbrev Line (k : ℕ) := Option (Fin (2*k))

def rows (k : ℕ) (a : Line k) (X : ℝ) : Prof K :=
  a.elim (A.extn R.b X) (fun i => A.emitted R k i.val X)

def height (k : ℕ) (a : Line k) : Port → Aut K → ℕ :=
  a.elim (fun _ _ => 0) (fun i => R.debit k i.val)

def orders (k : ℕ) (a : Line k) : Port → ℕ :=
  a.elim R.b (fun i => R.next k (i.val+1))

theorem height_le (hk : 0 < k) (a : Line k) (i : Port) (g : Aut K) :
    height R k a i g ≤ cap/k + 1 := by
  cases a with
  | none => exact Nat.zero_le _
  | some v => exact (R.progress hk v.isLt i g).2.2

theorem orders_le (hk : 0 < k) (a : Line k) (i : Port) : orders R k a i ≤ cap := by
  cases a with
  | none => exact (R.above i).trans ((R.ordered i).trans (R.bound i))
  | some v => exact ((R.between hk (v.val+1)).2 i).trans (R.bound i)

def layers (k : ℕ) (a : Line k) := A.levels (height R k a) (cap/k+1)
def leaves (k : ℕ) (a : Line k) := A.list (orders R k a) cap

theorem shape (hk : 0 < k) (a : Line k) (X : ℝ) :
    A.rows R k a X =
    stack (A.layers R k a) + ∑ j, A.T.fill (A.leaves R k a j) X := by
  rw [layers,A.stack_levels _ _ (height_le R hk a),leaves,A.sum_list _ _ (orders_le R hk a)]
  cases a with
  | none =>
    funext g u
    simp only [rows,height,orders,Option.elim,Pi.add_apply,core,ite_self,sum_const_zero,zero_add]
  | some _ => rfl

theorem tree_bound (z : ℕ) :
    Fintype.card (Port × Fin (2*z)) = 4*764*z := by
  rw [Fintype.card_prod,Fintype.card_fin,show Fintype.card Port = 2*764 by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]]
  ring

end Station

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.shape
#print axioms Station.tree_bound
