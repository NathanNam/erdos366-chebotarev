import CO11Gate
namespace Erdos366.LinearGate
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice Erdos366.Projection
open Erdos366.MixedGate Erdos366.RemovalGate
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open scoped Classical
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {α : Type} {u : Ultrafilter α} {T : Series u} {β : Type}
    {I J B C : Sector} {r H : ℝ} {t : Tree β Unit}
variable {W : World T} {F : Type} [CommRing F] [Finite F]
    {x y : β → W.Val (fun _ => F)} {z w : W.Val (fun _ => F)}

theorem child_depth {l k : ℕ} (hr : 0 ≤ r) (bd : r * 3^(max l k + 1) ≤ H) :
    (3*r)*3^l ≤ H ∧ (3*r)*3^k ≤ H := by
  have sub (n : ℕ) (hn : n ≤ max l k) : (3*r)*3^n ≤ H := by
    calc
      _ = r*3^(n+1) := by rw [pow_succ]; ring
      _ ≤ r*3^(max l k+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hn)) hr
      _ ≤ H := bd
  exact ⟨sub _ (le_max_left ..), sub _ (le_max_right ..)⟩

/-- The two realizations need not share any choices of fragments. -/
theorem circuit (p : β → F) (ht : Ordered I t)
    (old : QuotientTerm.Available W x t) (new : QuotientTerm.Available W y t)
    (d : Leaves (fun _ l => W.At (up H) (y l - timesBy W (p l) (x l))) t)
    (wo : Realizes W I (times (fun _ => F)) x t w)
    (zn : Realizes W I (times (fun _ => F)) y t z)
    (hr : 0 ≤ r) (bd : r*3^depth t ≤ H) :
    W.At (up r) (z - timesBy W (weight p t) w) := by
  induction t generalizing z w r with
  | leaf B l =>
    change w = x l at wo
    change z = y l at zn
    subst z w
    simp only [depth, pow_zero, mul_one] at bd
    change W.At (up H) _ at d
    exact World.At.cool d fun v => by simpa only [temp_up] using bd
  | node J e l k il ik =>
    cases e
    obtain ⟨a,b,u₁,u₂,po⟩ := wo
    obtain ⟨a',b',v₁,v₂,pn⟩ := zn
    have hl := ht.2.2.1
    have hk := ht.2.2.2
    rw [depth] at bd
    obtain ⟨bl,bk⟩ := child_depth hr bd
    exact gate (weight p l) (weight p k) (inside hl) (inside hk) ht.1 ht.2.1 hr
      (specialize_run hl old.1 u₁ r).2 (specialize_run hk old.2 u₂ r).2
      (specialize_run hl new.1 v₁ r).2 (specialize_run hk new.2 v₂ r).2
      (il hl old.1 new.1 d.1 u₁ v₁ (by positivity) bl)
      (ik hk old.2 new.2 d.2 u₂ v₂ (by positivity) bk) po pn


end
end Erdos366.LinearGate
