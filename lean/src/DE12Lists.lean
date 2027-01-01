import DD12Applied

namespace Erdos366.Paths
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

open Erdos366.SourceCost Erdos366.UniformStep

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


open Erdos366.Phases Erdos366.GroupOrder
open Erdos366.RunFactors (Closing Singles Frame Sized Added Slot observe)
open Erdos366.SingleRuns
open Erdos366.RunFactors (Layout)
variable {β : Type} {G k e : ℕ}

variable (B : Board β E G k e)
abbrev Signs (G k : ℕ) := Fin G → Fin (k+1)
abbrev Picks (G : ℕ) := Fin G → Fin (G^2)
abbrev Bands := List (Erdos366.Phases.Raw (lengthOf B) β E)

variable (s : Signs G k) (j : Picks G) (a : Fin G)
def endList (u : Bands B) :=
  grow (addition B (s a) a (j a)) u (count B (s a)+1)

/-- Before level zero there are no markers. At the right endpoint
we retain the whole last list, including its completion. -/
def initial : ℕ → Bands B
  | 0 => []
  | n+1 => if h : n < G then endList B s j ⟨n,h⟩ (initial n) else initial n

theorem install :
    initial B s j (a.val+1) = endList B s j a (initial B s j a.val) := by
  rw [initial,dite_eq_left a.isLt]

theorem count_end (u : Bands B) :
    (endList B s j a u).length = u.length + count B (s a) +
      (finish B (s a) a (j a)).length := by
  have last : addition B (s a) a (j a) (Fin.last (count B (s a))) =
      finish B (s a) a (j a) := by
    rw [← index_last,addition_last]
  unfold endList
  have gl := grow_next (addition B (s a) a (j a)) u (Fin.last (count B (s a)))
  rw [Fin.val_last,last] at gl
  rw [gl,List.length_append]
  exact congrArg (fun n => n + (finish B (s a) a (j a)).length)
    (before_count B (s a) a (j a) (fun _ : Unit => u) () _ le_rfl)

/-- Only the original completion at each symbol is tested. No
conditions on intermediate or accumulated lists appear here. -/
structure Caps (C : ℝ) : Prop where
  widths : ∀ (a : Fin G) (i : Fin (k+1)) (b : Fin (G^2)), ∀ r ∈ finish B i a b,
    Safe G C (top k (Real.log G)) r.2
  full : ∀ a i b, finish B i a b ≠ []
  size : ∀ a i b, (count B i : ℝ) + ((finish B i a b).length : ℝ) ≤ C

def Prior (C : ℝ) (n : ℕ) : Prop :=
  ((initial B s j n).length : ℝ) ≤ C*n ∧
  ∀ r ∈ initial B s j n, Local G r.2 ∧
    (owner G (Erdos366.CommonCuts.budget B.J B.P e k) r.1).val < n ∧
      Safe G C (top k (Real.log G)) r.2

variable {C : ℝ}
theorem limits_from (hc : 1 ≤ C) (cap : Caps B C)
    (pre : Prior B s j C a.val) (K : Type) :
    Limits B (s a) a (j a) (fun _ : K => initial B s j a.val) C (top k (Real.log G)) := by
  have bound := cap.size a (s a) (j a)
  have room : C*(a.val:ℝ) + C ≤ C*G := by
    rw [← mul_add_one]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast a.isLt) (zero_le_one.trans hc)
  have big : C ≤ C*G := (le_add_of_nonneg_left
    (mul_nonneg (zero_le_one.trans hc) (Nat.cast_nonneg a.val))).trans room
  refine ⟨fun _ r hr => pre.2 r hr,fun _ => ?_,cap.widths _ _ _,cap.full _ _ _,?_,hc.trans big⟩
  · exact (add_le_add pre.1 (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) bound)).trans room
  · exact (le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) bound).trans big

theorem before_level (t : Fin (lengthOf B) → ℝ) (hc : 1 ≤ C) (cap : Caps B C)
    (n : ℕ) (hn : n ≤ G) : Prior B s j C n := by
  induction n with
  | zero => simp [Prior,initial]
  | succ n ih =>
    let z : Fin G := ⟨n,hn⟩
    have pre := ih (by omega)
    have lim := limits_from B s j z hc cap pre Unit
    unfold Prior
    rw [show initial B s j (n+1) = _ from install B s j z]
    constructor
    · rw [count_end,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_assoc]
      exact add_le_add pre.1 (cap.size _ _ _)
    · intro r hr
      unfold endList at hr
      rcases grow_origin hr with old|⟨d,_,new⟩
      · exact ⟨(pre.2 r old).1,Nat.lt_succ_of_lt (pre.2 r old).2.1,(pre.2 r old).2.2⟩
      · have o := origin B (s z) z (j z) new
        refine ⟨o.2,?_,raw_safe B (s z) z (j z) t _ lim hc le_rfl new⟩
        rw [o.1]
        exact Nat.lt_succ_self n

theorem blank_entries (i : Fin (k+1)) (h : i = 0) (b b' : Fin (G^2)) :
    addition B i a b = addition B i a b' := by
  funext d
  obtain ⟨w,rfl⟩ := (index B i).surjective d
  cases w with
  | some w => rw [addition_one,addition_one]
  | none =>
    rw [addition_last,addition_last]
    unfold finish
    apply Erdos366.GroupOrder.entries_blank
    rw [h]
    exact B.blank

theorem prefix_lists (s' : Signs G k) (j' : Picks G)
    (n : ℕ) (same : ∀ a : Fin G, a.val < n → s a = s' a ∧ (s a = 0 ∨ j a = j' a)) :
    initial B s j n = initial B s' j' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [initial,ih (fun i hi => same i (by omega))]
    split
    · next h =>
      let z : Fin G := ⟨n,h⟩
      have eq := same z (Nat.lt_succ_self n)
      change endList B s j z _ = endList B s' j' z _
      unfold endList
      rw [← eq.1]
      rcases eq.2 with blank|pair
      · rw [blank_entries B z _ blank (j z) (j' z)]
      · rw [pair]
    · rfl

end
end Erdos366.Paths
