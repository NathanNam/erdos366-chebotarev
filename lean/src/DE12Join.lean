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

variable {C : ℝ} {D n u : ℕ}

/-- Concatenation with exact agreement at the shared observation.
All earlier observations, including those strictly within a level, survive. -/
theorem splice_history {a b : ℕ} {f g : ℕ → Erdos366.UniformStep.Stage E G}
    (left : History C D n u a f) (right : History C D n u b g) (meet : f a = g 0) :
    ∃ h : ℕ → Erdos366.UniformStep.Stage E G, History C D n u (a+b) h ∧
      (∀ i ≤ a, h i = f i) ∧ ∀ j, h (a+j) = g j := by
  let h : ℕ → Erdos366.UniformStep.Stage E G := fun i => if i ≤ a then f i else g (i-a)
  have first : ∀ i ≤ a, h i = f i := fun i hi => ite_eq_left hi
  have next : ∀ j, h (a+j) = g j := by
    intro j
    cases j with
    | zero => simpa only [Nat.add_zero] using (first a le_rfl).trans meet
    | succ j => simp only [h,ite_eq_right (show ¬ a + (j+1) ≤ a by omega),Nat.add_sub_cancel_left]
  refine ⟨h,?_,first,next⟩
  intro i hi
  by_cases lt : i < a
  · rw [first i lt.le,first (i+1) lt]
    exact left i lt
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
    rw [next, Nat.add_assoc, next]
    exact right j (by omega)

/-- A finite chain of local histories yields one history realizing
all prescribed boundary stages at their exact cumulative indices. -/
theorem chain_history (z : ℕ → Erdos366.UniformStep.Stage E G) (b : ℕ → ℕ) (mono : Monotone b)
    (base : b 0 = 0)
    (steps : ∀ i : Fin G, ∃ (r : ℕ) (g : ℕ → Erdos366.UniformStep.Stage E G),
        b (i.val+1) = b i.val + r ∧ g 0 = z i.val ∧ g r = z (i.val+1) ∧ History C D n u r g)
    (l : ℕ) (hl : l ≤ G) :
    ∃ f : ℕ → Erdos366.UniformStep.Stage E G, History C D n u (b l) f ∧
      ∀ i ≤ l, f (b i) = z i := by
  induction l with
  | zero =>
    refine ⟨z,?_,?_⟩
    · rw [base]
      exact fun i h => False.elim (Nat.not_lt_zero i h)
    · intro i hi
      rw [Nat.eq_zero_of_le_zero hi,base]
  | succ l ih =>
    obtain ⟨f,hf,old⟩ := ih (by omega)
    obtain ⟨r,g,e,h0,hr,hg⟩ := steps ⟨l,hl⟩
    obtain ⟨h,hh,L,R⟩ := splice_history hf hg ((old l le_rfl).trans h0.symm)
    refine ⟨h,?_,?_⟩
    · exact (show b (l+1) = b l + r from e).symm ▸ hh
    · intro i hi
      by_cases lt : i ≤ l
      · exact (L _ (mono lt)).trans (old i lt)
      · rw [show i = l+1 by omega,show b (l+1) = b l + r from e,R]
        exact hr

theorem every_interval {v : FinPlace E} {L : ScaledModel v 0}
    {S : WindowPrice.System E} (repr : Represents S L)
    (hc : 0 < C) (D n u d : ℕ) (A : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : ℕ), r ≤ G^d → ∀ f : ℕ → Erdos366.UniformStep.Stage E G,
      History C D n u r f → ∀ i j : ℕ, i ≤ j → j ≤ r →
      max (price L (f i) - price L (f j)) 0 ≤ 9 / (2 * (G:ℝ)^A) := by
  filter_upwards [uniform_level repr hc D n u d A] with G h
  intro r bound f hist i j le hj
  have seq : History C D n u (j-i) (fun l => f (i+l)) := by
    intro l lt
    simp only [← Nat.add_assoc]
    exact hist (i+l) (by omega)
  have loss := (h (j-i) (by omega) _ seq).2
  rw [Nat.add_zero,Nat.add_sub_of_le le] at loss
  exact max_le (by linarith only [loss]) (by positivity)


end
end Erdos366.Paths
