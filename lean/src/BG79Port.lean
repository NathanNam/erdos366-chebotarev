import BG79Vector
import BG79Both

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

/-- A vector in its own context. No independence between coordinates. -/
structure Input (T : Series u) (F : Type) [Field F] [Finite F] (B : Sector) (n : ℕ) where
  P : α → Type
  [fin : ∀ i, Finite (P i)]
  [ne : ∀ i, Nonempty (P i)]
  ctx : Ctx T P
  val : ∀ i, P i → Vec n F
  floor : Floor ctx B val

attribute [instance] Input.fin Input.ne

def atom (T : Series u) (F : Type) [Field F] [Finite F] (B : Sector) (n : ℕ) :
    Input T F B n := ⟨_,factor T B n F,fun _ => id,factor_floor T B n F⟩

def deficitAt (x : Input T F B n) (h : ℝ) := gap x.ctx B x.val h

def multiply (x : Input T F B n) (y : Input T F C n) (i : α) (t : x.P i × y.P i) :
    Vec (2*n) F := convolution n F (x.val i t.1) (y.val i t.2)

def Joined (I : Sector) (x : Input T F B n) (y : Input T F C n) (z : Input T F J (2*n)) :=
  ∃ (l : ∀ i, z.P i → x.P i × y.P i) (b : Asymptotic u),
    FreePath (x.ctx.prod y.ctx) z.ctx l b ∧
    Follows z.ctx I J (fun i => multiply x y i ∘ l i) z.val

theorem product_ready (l : B ≤ I) (r : C ≤ I) (x : Input T F B n) (y : Input T F C n) :
    Floor (x.ctx.prod y.ctx) I (multiply x y) := by
  have hx := floor_pull x.floor (x.ctx.prod_ext_left y.ctx)
  have hy := floor_pull y.floor (x.ctx.prod_ext_right y.ctx)
  refine ⟨?_,(hx.2.pair hy.2).map (fun _ t => convolution n F t.1 t.2)⟩
  filter_upwards [hx.1,hy.1] with i ax ay
  intro v w e
  exact congrArg₂ (fun a b => convolution n F a b) (ax.mono l e) (ay.mono r e)

theorem form {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (l : B ≤ I) (r : C ≤ I) (j : J ≤ I) (x : Input T F B n) (y : Input T F C n) :
    ∃ z : Input T F J (2*n), Joined I x y z := by
  obtain ⟨P,pf,pn,Γ,f,b,z,path,fr⟩ := attach_one hc j (product_ready l r x y)
  exact ⟨⟨P,Γ,z,fr.1⟩,f,b,path,fr⟩

theorem raw_gap (l : B ≤ I) (r : C ≤ I) (j : J ≤ I)
    {x : Input T F B n} {y : Input T F C n} {z : Input T F J (2*n)}
    (e : Joined I x y z) (h : ℝ) :
    deficitAt z h =
      shortfall x.ctx y.ctx I J (fun _ => convolution n F) x.val y.val h := by
  obtain ⟨f,b,path,fr⟩ := e
  have m := exchange j (floor_pull (product_ready l r x y) (extends_free path)) fr h
  have a := preserved path ⟨fun _ => Vec (2*n) F, screen T I J (fun _ => Vec (2*n) F) h, multiply x y⟩
  exact congrArg (volume T J (fun _ => Vec (2*n) F) h - ·) (m.symm.trans a)

end
end Erdos366.ReplaceGate
