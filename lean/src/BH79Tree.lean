import BH79Spin

namespace Erdos366.SiteGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.TapPrice Erdos366.GateExpansion Erdos366.BaseChange
open Erdos366.FreshGate Erdos366.ReplaceGate
open Erdos366.Nested (Shares)
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {F : Type} [Field F] [Finite F] {n : ℕ}
    {g : Angle} {d h : ℝ} {I B C J : Sector}

/-- Equal totals in the two child subtrees. No balance of depths required. -/
inductive Plan : ℕ → Type
  | leaf (n : ℕ) : Plan n
  | fork {n : ℕ} (l r : Plan n) : Plan (2*n)

def depth : {k : ℕ} → Plan k → ℕ
  | _,.leaf _ => 0
  | _,.fork l r => max (depth l) (depth r) + 1

def factorSum : {k : ℕ} → Plan k → ℝ
  | _,.leaf _ => 0
  | _,.fork l r => 1+3*factorSum l+3*factorSum r

def plan : {J : Sector} → {k : ℕ} → Layout ambient J k → Plan k
  | _,_, .leaf _ k _ => .leaf k
  | _,_, .fork _ _ _ l r => .fork (plan l) (plan r)

theorem factor_eq (t : Layout ambient J n) : factorSum (plan t) = weight t := by
  induction t with
  | leaf => rfl
  | fork _ _ _ _ _ a b => rw [plan,factorSum,weight,a,b]

/-- The source's angular rule on a given layout. -/
def Directed (d : ℝ) : {J : Sector} → {k : ℕ} → Layout ambient J k → Prop
  | _,_,.leaf .. => True
  | _,_,.fork (B := B) (C := C) J _ _ l r =>
    Spin (pivot J) (-d) (halfWidth d) B ∧ Spin (pivot J) d (halfWidth d) C ∧
      Directed d l ∧ Directed d r

def space (d : ℝ) (A : Plan n) := 2*(depth A:ℝ)*d

theorem room {x R : ℝ} (hp : 0 < d) (l r : Plan n)
    (e : |x| + space d (.fork l r) ≤ R*d) :
    |x| ≤ R*d ∧ |x|+2*d+space d l ≤ R*d ∧ |x|+2*d+space d r ≤ R*d := by
  have a : (depth l:ℝ) ≤ max (depth l:ℝ) (depth r:ℝ) := le_max_left _ _
  have b : (depth r:ℝ) ≤ max (depth l:ℝ) (depth r:ℝ) := le_max_right _ _
  unfold space at *
  rw [depth] at e
  push_cast at e
  have m := mul_le_mul_of_nonneg_right a hp.le
  have k := mul_le_mul_of_nonneg_right b hp.le
  have p : 0 ≤ (depth l:ℝ)*d := by positivity
  exact ⟨by linarith,by linarith,by linarith⟩


end
end Erdos366.SiteGate
