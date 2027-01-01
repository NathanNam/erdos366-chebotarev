import SK1855End
import DE12Shared

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.RunFactors (Closing Singles Slot Frame)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns
open Erdos366.QuotientTerm Erdos366.DigitPrice Erdos366.DigitLifts
open scoped NumberField
variable {k e : ℕ} (B : Board L E G k e) (s : Fin (k+1))

structure Supply1856 where
  p : Fin (k+1) → ℕ
  q : ∀ s, Block B s → ℕ
  eqn : ∀ s, B.R (some s) = Real.log (p s)
  hp : ∀ s, (p s).Prime
  sp : ∀ s, Split E (p s)
  place : ∀ s, Nonempty (PPlace E (p s))
  near : ∀ s b, near1852 B s b (q s b)

abbrev Factors1856 := Fin G → (s : Fin (k+1)) → Steps B s → L → Section1817 E

def relax1856 (P : Erdos366.Paths.Supply B) : Supply1856 B :=
  ⟨P.p,P.q,P.eqn,P.hp,P.sp,P.place,fun a b => near_of1852 B a b (P.near a b)⟩

variable (P₀ : Supply1856 B) (t : Fin (lengthOf B) → ℝ)

def Rates1856 (m : Factors1856 B) : Prop :=
  ∀ (a : Fin G) (s : Fin (k+1)),
    (∀ j d, Unit1855 G (top k (Real.log G)) (m a s) d (prime B s (P₀.p s) (P₀.q s) d)
       (translated B s a j t d)) ∧
    ∀ i, ∃ z : ℤ, z ≠ 0 ∧ ∏ d, (((m a s d) i).value : E) = (z:E)

theorem shared1856 {x : Fin (lengthOf B) → Fin (k+1) → ℝ}
    (pl : Erdos366.GroupOrder.Placed G B.J B.P B.R e x t)
    (hl : 1 ≤ log G) (big : B.C + 2 + Erdos366.RunFactors.budget E ≤ (log G)^8) :
    ∃ m, Rates1856 B P₀ t m ∧ ∀ a b s, m a s = m b s := by
  choose M pro good using fun s => level1855 B s (P₀.p s) (P₀.q s)
    (P₀.hp s) (P₀.near s) hl big
  refine ⟨fun _ s => M s,?_,fun _ _ _ => rfl⟩
  intro a s
  refine ⟨?_,pro s⟩
  intro j d
  have last := indexed_closing B s a j t (P₀.p s) (P₀.q s) pl
    (P₀.eqn s) (P₀.hp s) (P₀.sp s) (P₀.place s)
  rw [prime_last] at last
  exact good s a j t last d

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Supply1856
#print axioms Erdos366.Skeleton.Neutral.Factors1856
#print axioms Erdos366.Skeleton.Neutral.relax1856
#print axioms Erdos366.Skeleton.Neutral.Rates1856
#print axioms Erdos366.Skeleton.Neutral.shared1856
