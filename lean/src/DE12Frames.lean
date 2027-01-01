import DE12Shared
import DE12Lists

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

variable (B : Board β E G k e) (s : Signs G k)

def clock : ℕ → ℕ
  | 0 => 0
  | n+1 => if h : n < G then clock n + (count B (s ⟨n,h⟩) + 1) else clock n

theorem time_next (a : Fin G) :
    clock B s (a.val+1) = clock B s a.val + (count B (s a)+1) := by
  rw [clock,dite_eq_left a.isLt]

theorem time_mono : Monotone (clock B s) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [clock]
  split
  · exact Nat.le_add_right _ _
  · exact le_rfl

theorem time_limit (n : ℕ) : clock B s n ≤ n * stride B := by
  induction n with
  | zero => simp [clock]
  | succ n ih =>
    rw [clock,Nat.succ_mul]
    split
    · exact Nat.add_le_add ih (step_le B _)
    · exact ih.trans (Nat.le_add_right _ _)

variable [Fintype β] {K : Type} [Fintype K] [Nonempty K]
  {δ : 𝓞 E} {tag : β → Sector} {I : Sector} {tree : Tree β Unit}

abbrev Update (G : ℕ) (δ : 𝓞 E) (K : Type) [Fintype K] [Nonempty K]
    (tag : β → Sector) (I : Sector) (tree : Tree β Unit) :=
  (β → Multiplier E) → Frame G δ K tag I tree → Frame G δ K tag I tree

variable (F : Update G δ K tag I tree) (m : Factors B)
  (start : Frame G δ K tag I tree) (a : Fin G)

def inside : ℕ → Frame G δ K tag I tree
  | 0 => start
  | n+1 => if h : n < count B (s a)+1 then
      F (m a (s a) ⟨n,h⟩) (inside n) else inside n

theorem update_at (d : Steps B (s a)) :
    inside B s F m start a (d.val+1) =
      F (m a (s a) d) (inside B s F m start a d.val) := by
  rw [inside,dite_eq_left d.isLt]

def frames : ℕ → Frame G δ K tag I tree
  | 0 => start
  | n+1 => if h : n < G then
      inside B s F m (frames n) ⟨n,h⟩ (count B (s ⟨n,h⟩)+1) else frames n

theorem boundary :
    frames B s F m start (a.val+1) =
      inside B s F m (frames B s F m start a.val) a (count B (s a)+1) := by
  rw [frames,dite_eq_left a.isLt]

theorem prefix_frames (s' : Signs G k) (n : ℕ)
    (same : ∀ i : Fin G, i.val < n → s i = s' i) :
    frames B s F m start n = frames B s' F m start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [frames,ih (fun i hi => same i (by omega))]
    split
    · next h =>
      let z : Fin G := ⟨n,h⟩
      have eq := same z (Nat.lt_succ_self n)
      have it (q : Frame G δ K tag I tree) (r : ℕ) :
          inside B s F m q z r = inside B s' F m q z r := by
        induction r with
        | zero => rfl
        | succ r step =>
          simp only [inside,step]
          rw [eq]
      rw [it,eq]
    · rfl

variable {C V : ℝ} {c : β → ℝ} {n : ℕ} {P : Supply B}
  {t : Fin (lengthOf B) → ℝ} (j : Picks G)

/-- A single set of estimates for the whole path. This input has neither
a previous-stage alphabet bound nor a per-move layout as a field. -/
structure Conditions (B : Board β E G k e)
    (t : Fin (lengthOf B) → ℝ) (C V : ℝ) (n : ℕ)
    (tag : β → Sector) (tree : Tree β Unit) (c : β → ℝ) : Prop where
  two : 2 ≤ (G:ℝ)
  logs : 4 ≤ Real.log G
  one : 1 ≤ C
  cap : Caps B C
  pos : ∀ i, 0 < c i
  small : ∀ i, |Real.log (c i)| ≤ (G:ℝ)/2
  mass : ∀ i, (tag i).mass ≤ (rootSector tree).mass * C
  v1 : 1 ≤ V
  fixed : Real.log (fieldCost E) ≤ V
  tall : top k (Real.log G) ≤ V
  poly : top k (Real.log G) ≤ C * Real.log G ^ n
  place : ∃ x, Positions G (Real.log G) B.R x t

omit [Fintype β] in
theorem layouts_at (H : Conditions B t C V n tag tree c) (M : Rates B P t m)
    (K : Type) (d : Steps B (s a)) :
    Layout G C n tag tree c (prime B (s a) (P.p (s a)) (P.q (s a)) d)
      (lists B (s a) a (j a) t (fun _ : K => initial B s j a.val) d.val)
      (Erdos366.SingleRuns.translated B (s a) a (j a) t d) := by
  have pre := before_level B s j t H.one H.cap a.val a.isLt.le
  have lim := limits_from B s j a H.one H.cap pre K
  obtain ⟨x,pl⟩ := H.place
  exact layouts B (s a) a (j a) t _ pl lim H.one le_rfl H.pos H.small H.mass H.poly _
    (fun b => ((M a (s a)).1 (j a) b).2.2.2.1) d

/-- Absolute height budget. The index is the number of additions from
the start of the entire path, including all preceding completions. -/
def heightAt (V : ℝ) (l : ℕ) := 2*V*((l:ℝ)+1)

variable (valid : ∀ u q, Added u q (F u q))

include valid j in
theorem interior_size (H : Conditions B t C V n tag tree c) (M : Rates B P t m)
    (init : Sized (heightAt V (clock B s a.val)) start)
    (r : ℕ) (hr : r ≤ count B (s a)+1) :
    Sized (heightAt V (clock B s a.val + r)) (inside B s F m start a r) := by
  induction r with
  | zero => exact init
  | succ r ih =>
    let d : Steps B (s a) := ⟨r,hr⟩
    have layout := layouts_at B s m a j H M K d
    have old := ih (by omega)
    have bound := Erdos366.RunFactors.advance_size H.two (le_trans (by norm_num) H.logs)
      H.v1 H.fixed H.pos (widen_slot H.tall ((M a (s a)).1 (j a) d)) layout
      (valid _ _) (clock B s a.val+r) old
    rw [show inside B s F m start a (r+1) = _ from update_at B s F m start a d]
    simpa only [heightAt,← Nat.add_assoc,Nat.cast_add,Nat.cast_one] using bound

include valid j in
theorem frames_size (H : Conditions B t C V n tag tree c) (M : Rates B P t m)
    (init : Sized V start) (r : ℕ) (hr : r ≤ G) :
    Sized (heightAt V (clock B s r)) (frames B s F m start r) := by
  induction r with
  | zero =>
    apply Erdos366.RunFactors.enlarge_size init
    simp only [heightAt,clock,Nat.cast_zero,zero_add,mul_one]
    linarith only [H.v1]
  | succ r ih =>
    let z : Fin G := ⟨r,hr⟩
    rw [show frames B s F m start (r+1) = _ from boundary B s F m start z,
        show clock B s (r+1) = _ from time_next B s z]
    exact interior_size B s F m _ z j valid H M (ih (by omega)) _ le_rfl


end
end Erdos366.Paths
