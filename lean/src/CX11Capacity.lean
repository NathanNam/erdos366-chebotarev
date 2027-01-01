import CX11Fixed

namespace Erdos366.SourceCost
open Erdos366.DigitLifts

noncomputable section
open Erdos366.PacketCosts
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Module Erdos366.LinearGate Erdos366.DigitPrice Erdos366.ReturnGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.ShadowHeight
open Erdos366.WidthRange Erdos366.RawPacket Erdos366.RingGate
set_option maxHeartbeats 10500000
set_option maxRecDepth 11500
open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate

open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
open Erdos366.PacketFamily

open Erdos366.MarkerFee

open OAI.NumberTheory.Beal.Profile
open Erdos366.FreshGate (raw)
open scoped NumberField

variable {E : Type} [Field E] [NumberField E] {β K : Type}

/-- Each occurrence costs b times a full window at the common top.
Keep the list of packet occurrences rather than summing over a finset. -/
def amount (b : ℕ) (tag : β → Sector) (ε T : ℝ) (r : Entry β E) :=
  b * (tag r.leaf).mass * T * (Real.log (r.hi / r.lo) + 2 * ε)

def totalCapacity (b : ℕ) (tag : β → Sector) (ε T : ℝ)
    (R : K → List (Entry β E)) (order : List K) :=
  ((order.flatMap R).map (amount b tag ε T)).sum

theorem one_capacity (b : ℕ) (tag : β → Sector) (ε T : ℝ)
    (l : List (Entry β E)) (ht : ∀ r ∈ l, r.height = T) :
    (l.map (amount b tag ε T)).sum = capacity b tag ε l := by
  unfold capacity
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  unfold amount scalarCost
  rw [ht r hr]
  ring

theorem packet_sum (b : ℕ) (tag : β → Sector) (ε T : ℝ)
    (R : K → List (Entry β E)) (order : List K)
    (ht : ∀ a, ∀ r ∈ R a, r.height = T) :
    totalCapacity b tag ε T R order =
      (order.map fun a => capacity b tag ε (R a)).sum := by
  induction order with
  | nil => rfl
  | cons a order ih =>
    unfold totalCapacity at *
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, one_capacity b tag ε T _ (ht a),
      List.map_cons, List.sum_cons]

theorem order_sum [Fintype K] (order : List K)
    (all : ∀ a, a ∈ order) (size : order.length = Fintype.card K) (f : K → ℝ) :
    (order.map f).sum = ∑ a, f a := by
  classical
  have cover : order.toFinset = Finset.univ := by
    ext a
    simp only [List.mem_toFinset, all, Finset.mem_univ]
  have nd : order.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (order : Multiset K))).mp
    change order.toFinset.card = order.length
    rw [cover, Finset.card_univ, size]
  rw [← List.sum_toFinset f nd, cover]

theorem total_eq [Fintype K] (b : ℕ) (tag : β → Sector) (ε T : ℝ)
    (R : K → List (Entry β E)) (order : List K)
    (all : ∀ a, a ∈ order) (size : order.length = Fintype.card K)
    (ht : ∀ a, ∀ r ∈ R a, r.height = T) :
    totalCapacity b tag ε T R order = ∑ a, capacity b tag ε (R a) :=
  (packet_sum b tag ε T R order ht).trans (order_sum order all size _)

/-- An actual extra common list changes the capacity by the packet count
times its own capacity. It is not merged with matching earlier entries. -/
theorem append_capacity [Fintype K] (b : ℕ) (tag : β → Sector) (ε T : ℝ)
    (R : K → List (Entry β E)) (extra : List (Entry β E)) (order : List K)
    (all : ∀ a, a ∈ order) (size : order.length = Fintype.card K)
    (ht : ∀ a, ∀ r ∈ R a, r.height = T) (he : ∀ r ∈ extra, r.height = T) :
    totalCapacity b tag ε T (fun a => R a ++ extra) order =
      totalCapacity b tag ε T R order + (Fintype.card K:ℝ) * (extra.map (amount b tag ε T)).sum := by
  have both : ∀ a, ∀ r ∈ R a ++ extra, r.height = T := by
    intro a r hr
    exact (List.mem_append.mp hr).elim (ht a r) (he r)
  rw [total_eq _ _ _ _ _ _ all size both, total_eq _ _ _ _ _ _ all size ht, one_capacity _ _ _ _ _ he]
  simp only [capacity,List.map_append,List.sum_append,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]

end
end Erdos366.SourceCost
