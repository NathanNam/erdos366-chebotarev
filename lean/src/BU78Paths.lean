import Widths
import Angles
import FixedBatch
import Averaging

namespace Erdos366.SameGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.BatchGate Erdos366.MomentProof Erdos366.CellGate
open Erdos366.WidthRange Erdos366.RingGate Erdos366.CollisionGate
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open scoped Classical Topology
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {β : Type}

/-- No leaf label occurs in both branches. No balancing assumption. -/
def Separate : Tree β Unit → Prop
  | .leaf _ _ => True
  | .node _ _ l r => Separate l ∧ Separate r ∧ ∀ n, occurs n l → ¬ occurs n r

def level : Tree β Unit → β → ℕ
  | .leaf _ _, _ => 0
  | .node _ _ l r, n => (if occurs n l then level l n else level r n) + 1

def sectorOf : Tree β Unit → β → Sector
  | .leaf J _, _ => J
  | .node _ _ l r, n => if occurs n l then sectorOf l n else sectorOf r n

def share (t : Tree β Unit) (n : β) : ℝ := 1 / (2:ℝ)^level t n

def denom (t : Tree β Unit) := 2 ^ depth t

theorem level_le (t : Tree β Unit) (n : β) : level t n ≤ depth t := by
  induction t with
  | leaf => exact le_rfl
  | node _ _ l r il ir =>
    rw [level,depth]
    split
    · exact Nat.succ_le_succ (il.trans (le_max_left _ _))
    · exact Nat.succ_le_succ (ir.trans (le_max_right _ _))

theorem clears (t : Tree β Unit) (n : β) :
    share t n * (denom t:ℝ) = ((2^(depth t - level t n) : ℕ):ℝ) := by
  have eq : (2:ℝ)^depth t = 2^level t n * 2^(depth t - level t n) := by
    rw [← pow_add,Nat.add_sub_of_le (level_le t n)]
  unfold share denom
  push_cast
  rw [eq]
  field_simp

theorem tags {t : Tree β Unit} (ht : Separate t) (tag : β → Sector)
    (h : ∀ n, occurs n t → tag n = sectorOf t n) : labels tag t := by
  induction t with
  | leaf J n => exact (h n rfl).symm
  | node J m l r il ir =>
    refine ⟨il ht.1 (fun n hn => ?_),ir ht.2.1 (fun n hn => ?_)⟩
    · rw [h n (Or.inl hn),sectorOf,ite_eq_left hn]
    · have no : ¬ occurs n l := fun e => ht.2.2 n e hn
      rw [h n (Or.inr hn),sectorOf,ite_eq_right no]

/-- Rotating the tree preserves every occurrence, every depth and the
number of internal nodes. Leaf labels can therefore be fixed before G. -/
theorem transport {t u : Tree β Unit} {η : ℝ} (h : Matches η t u) (ht : Separate t) :
    Separate u ∧ nodes u = nodes t ∧ (∀ n, occurs n u ↔ occurs n t) ∧ level u = level t := by
  induction t generalizing u with
  | leaf J n =>
    cases u with
    | leaf B m =>
      change n = m at h
      subst m
      exact ⟨trivial,rfl,fun _ => Iff.rfl,rfl⟩
    | node => exact False.elim h
  | node J m l r il ir =>
    cases u with
    | leaf => exact False.elim h
    | node K k a b =>
      obtain ⟨sa,na,oa,da⟩ := il h.2.2.1 ht.1
      obtain ⟨sb,nb,ob,db⟩ := ir h.2.2.2 ht.2.1
      refine ⟨⟨sa,sb,fun n x y => ht.2.2 n ((oa n).mp x) ((ob n).mp y)⟩,?_,
        fun n => or_congr (oa n) (ob n),?_⟩
      · rw [nodes,nodes,na,nb]
      · funext n
        simp only [level,da,db,oa]

/-- Exactly one copy of the width survives even in an unbalanced tree.
The additive error is charged to each leaf occurrence. -/
theorem sum_width {t : Tree β Unit} (ht : Separate t) (f : β → ℝ) (W C : ℝ)
    (hf : ∀ n, occurs n t → f n = share t n * W + C) :
    Erdos366.ShadowHeight.total f t = W + ((nodes t:ℝ) + 1)*C := by
  induction t generalizing W with
  | leaf J n =>
    have v := hf n rfl
    simpa [Erdos366.ShadowHeight.total,nodes,share,level] using v
  | node J m l r il ir =>
    have a := il ht.1 (W/2) (fun n hn => by
      rw [hf n (Or.inl hn),share,level,ite_eq_left hn,share,pow_succ]
      ring)
    have b := ir ht.2.1 (W/2) (fun n hn => by
      have no : ¬ occurs n l := fun e => ht.2.2 n e hn
      rw [hf n (Or.inr hn),share,level,ite_eq_right no,share,pow_succ]
      ring)
    rw [Erdos366.ShadowHeight.total,a,b,nodes]
    push_cast
    ring

end
end Erdos366.SameGate
