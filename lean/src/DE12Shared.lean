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

/-- The supplied primes are indexed by the symbol and by the run, never
by the candidate. This record makes no claim that such primes exist. -/
structure Supply where
  p : Fin (k+1) → ℕ
  q : ∀ s, Block B s → ℕ
  eqn : ∀ s, B.R (some s) = Real.log (p s)
  hp : ∀ s, (p s).Prime
  sp : ∀ s, Split E (p s)
  place : ∀ s, Nonempty (PPlace E (p s))
  near : ∀ s b, Near B s b (q s b)

abbrev Factors := Fin G → (s : Fin (k+1)) → Steps B s → β → Multiplier E
abbrev stride := k * B.J.length * e + 1

variable (P : Supply B) (t : Fin (lengthOf B) → ℝ)

def Rates (m : Factors B) : Prop :=
  ∀ (a : Fin G) (s : Fin (k+1)),
    (∀ j d, Slot G (top k (Real.log G)) (prime B s (P.p s) (P.q s) d)
       (translated B s a j t d) (m a s d)) ∧
    ∀ i, ∃ z : ℤ, z ≠ 0 ∧ ∏ d, (((m a s d) i).value : E) = (z:E)

theorem widen_slot {w V : ℝ} {R : List (Entry β E)} {m : β → Multiplier E}
    (le : w ≤ V) (h : Slot G w p R m) : Slot G V p R m := by
  obtain ⟨sp,pl,gen,lp,rest⟩ := h
  exact ⟨sp,pl,fun i σ => (gen i σ).trans (Real.exp_le_exp.mpr le),lp.trans le,rest⟩

theorem new_closing {w : ℝ} {R S : List (Entry β E)} {m : β → Multiplier E}
    (r : Closing G w p R) (s : Closing G w p S)
    (h : Slot G w p R m) (h' : ∃ a, Slot G w p S a) : Slot G w p S m := by
  obtain ⟨a,_,place,_⟩ := h'
  obtain ⟨sp,_,gen,lp,v,hv⟩ := h
  refine ⟨sp,place,gen,lp,v,fun i => ?_⟩
  rw [s.2.2.2.2.1 i,← r.2.2.2.2.1 i]
  exact hv i

/-- The same multiplier tuple works at every candidate, even for
nonblank symbols. Only the completion's placement needs to be changed. -/
theorem shared_factors [IsGalois ℚ E] {x : Fin (lengthOf B) → Fin (k+1) → ℝ}
    (pl : Erdos366.GroupOrder.Placed G B.J B.P B.R e x t)
    (hl : 1 ≤ Real.log G)
    (big : B.C + 2 + Erdos366.RunFactors.budget E ≤ (Real.log G)^8) :
    ∃ m, Rates B P t m := by
  have ex : ∀ (a : Fin G) (s : Fin (k+1)), ∃ m : Steps B s → β → Multiplier E,
      (∀ j d, Slot G (top k (Real.log G)) (prime B s (P.p s) (P.q s) d)
        (translated B s a j t d) (m d)) ∧
      ∀ i, ∃ z : ℤ, z ≠ 0 ∧ ∏ d, ((m d i).value : E) = (z:E) := by
    intro a s
    have hg : 0 < G := Nat.zero_lt_of_lt a.isLt
    let j₀ : Fin (G^2) := ⟨0,pow_pos hg 2⟩
    have all := fun j => indexed_closing B s a j t (P.p s) (P.q s) pl
      (P.eqn s) (P.hp s) (P.sp s) (P.place s)
    obtain ⟨m,sm,prod⟩ := level_factors B s a j₀ t (P.p s) (P.q s)
      pl hl big (P.eqn s) (P.hp s) (P.sp s) (P.place s) (P.near s)
    refine ⟨m,?_,prod⟩
    intro j d
    obtain ⟨w,rfl⟩ := (index B s).surjective d
    cases w with
    | none =>
      apply new_closing (all j₀) (all j) (sm _)
      obtain ⟨b,h,_⟩ := Erdos366.RunFactors.closing_factor (all j)
      exact ⟨b,h⟩
    | some w =>
      have h := sm (index B s (some w))
      simpa only [Erdos366.SingleRuns.translated,Erdos366.SingleRuns.addition_one] using h
  choose m hm using ex
  exact ⟨m,hm⟩

theorem step_le (s : Fin (k+1)) : count B s + 1 ≤ stride B :=
  Nat.add_le_add_right (Nat.mul_le_mul_right e (Nat.mul_le_mul_right _ (Nat.sub_le k s.val))) 1


end
end Erdos366.Paths
