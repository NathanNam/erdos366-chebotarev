import BH79Tree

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

inductive Shape where
  | tip
  | branch (l r : Shape)

def levels : Shape → ℕ
  | .tip => 0
  | .branch l r => max (levels l) (levels r) + 1

def shape : {k : ℕ} → Plan k → Shape
  | _,.leaf _ => .tip
  | _,.fork l r => .branch (shape l) (shape r)

theorem shape_depth (a : Plan n) : levels (shape a) = depth a := by
  induction a with
  | leaf => rfl
  | fork _ _ l r => rw [shape,levels,depth,l,r]

theorem halves (a : Plan n) : 2^depth a ∣ n := by
  induction a with
  | leaf => simp [depth]
  | fork l r il ir =>
    rw [depth,pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
    rcases le_total (depth l) (depth r) with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]

/-- The exact denominator test, including unequal depths. -/
theorem lengths (S : Shape) (k : ℕ) :
    (∃ a : Plan k, shape a = S) ↔ 2^levels S ∣ k := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [shape_depth]
    exact halves a
  · induction S generalizing k with
    | tip => intro; exact ⟨.leaf k,rfl⟩
    | branch l r il ir =>
      rw [levels,pow_succ']
      rintro ⟨m,rfl⟩
      rw [mul_assoc]
      obtain ⟨a,ha⟩ := il _ (dvd_mul_of_dvd_left
        (pow_dvd_pow 2 (le_max_left (levels l) (levels r))) m)
      obtain ⟨b,hb⟩ := ir _ (dvd_mul_of_dvd_left
        (pow_dvd_pow 2 (le_max_right (levels l) (levels r))) m)
      exact ⟨.fork a b,by rw [shape,ha,hb]⟩

/-- Every path to a leaf is assigned its prescribed integral length. -/
def allocation (k : ℕ) : {n : ℕ} → Plan n → ℕ → Prop
  | n,.leaf _,i => 2^i*n = k
  | _,.fork l r,i => allocation k l (i+1) ∧ allocation k r (i+1)

theorem allocate (a : Plan n) (k i : ℕ) (e : 2^i*n = k) : allocation k a i := by
  induction a generalizing i with
  | leaf => exact e
  | fork l r il ir =>
    rw [allocation]
    exact ⟨il _ (by rw [pow_succ,mul_assoc,e]),ir _ (by rw [pow_succ,mul_assoc,e])⟩


end
end Erdos366.SiteGate
