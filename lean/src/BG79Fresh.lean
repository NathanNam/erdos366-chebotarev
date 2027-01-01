import BG79Both
import BG79Vector
import BG79Geometry

namespace Erdos366.ReplaceGate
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
open Erdos366.TapPrice Erdos366.GateExpansion
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.GateHeat
open Erdos366.Nested (Shares)
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {F : Type} [Field F] [Finite F] {n : ℕ}
    {g : Angle} {d h : ℝ} {I B C J : Sector}

def cost0 (T : Series u) (F : Type) [Field F] [Finite F]
    (I B C J : Sector) (n : ℕ) (h : ℝ) :=
  rate (factor T B n F) (factor T C n F) (Probe.mask (I := I) J 0 (up h))
    (fun _ => convolution n F) (fun _ => id) (fun _ => id)

def loss (T : Series u) (F : Type) [Field F] [Finite F]
    (I B C J : Sector) (n : ℕ) (h : ℝ) :=
  volume T J (fun _ => Vec (2*n) F) h - cost0 T F I B C J n h

theorem cash (T : Series u) (F : Type) [Field F] [Finite F] (B : Sector) (n : ℕ) (h : ℝ) :
    volume T B (fun _ => Vec n F) h =
      Asymptotic.const u (h*B.mass*Real.log (Nat.card F)*n) := by
  rw [volume,Probe.len_tap,Sector.dot_up,Asymptotic.mk_const]
  unfold Vec
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow]
  congr 1
  ring

theorem atom_zero (T : Series u) (F : Type) [Field F] [Finite F] (B : Sector)
    (n : ℕ) (hh : 0 ≤ h) : gap (factor T B n F) B (fun _ => id) h = 0 := by
  let p : Probe T B (fun _ => Vec n F) := Probe.tap (up h)
  have f := factor_floor T B n F
  have e := price_read T (fun _ => Env.atom B (Vec n F)) p (fun _ => id)
    (.of_forall fun _ => Env.typed_atom)
  have k := Internal.Probe.cost_read_id (L := T) (I := B) (Y := fun _ => Vec n F) p
  have c : (p.read (fun _ => id) : Read T (fun _ => Env.atom B (Vec n F))).cost =
      p.defect (Probe.tap 0) := k
  unfold p at e c
  rw [e,ordinary f.1,tariff T B _ hh] at c
  exact sub_eq_zero.mpr c.symm

theorem raw_bill (T : Series u) (F : Type) [Field F] [Finite F] (j : J ≤ g.all)
    (n : ℕ) (h : ℝ) :
    cost0 T F g.all g.left g.right J n h = bill T g n F J h := by
  have typ : ∀ᶠ _i : α in u, (Segre.env g n F).Typed g.all padded := .of_forall fun _ => Segre.typed _
  rw [FreshGate.bill,padding T j,price_read _ _ _ _ typ]
  exact (split_entry T g n F).inc (screen T g.all J (fun _ => Vec (2*n) F) h)
    (fun _ => padded)

theorem known (s : Segre.Saturated T) (fit : Fits d J g) (F : Type) [Field F] [Finite F]
    (n : ℕ) (hh : 0 ≤ h) :
    loss T F g.all g.left g.right J n h ≤
      Asymptotic.const u (h*J.mass*Real.log (Nat.card F)*(Real.sqrt (2*(n:ℝ))+72*d*(2*(n:ℝ)))) := by
  rw [loss,cash,raw_bill T F fit.inside]
  push_cast
  exact (deficit s fit n F hh).2

end
end Erdos366.ReplaceGate
