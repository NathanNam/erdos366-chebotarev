import BG79Port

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

/-- Sectors and lengths in a fixed frame. The length can change at each gate. -/
inductive Layout (I : Sector) : Sector → ℕ → Type
  | leaf (B : Sector) (n : ℕ) (e : B ≤ I) : Layout I B n
  | fork {B C : Sector} {n : ℕ} (J : Sector) (j : J ≤ I) (g : Shares B C J)
      (left : Layout I B n) (right : Layout I C n) : Layout I J (2*n)

theorem inside (t : Layout I B n) : B ≤ I := by
  cases t with
  | leaf _ _ e => exact e
  | fork _ j _ _ _ => exact j

/-- Each subtree lives in a separate context. At the join their product
is extended by supplied attachments and a persistent restriction. -/
inductive Built (T : Series u) (F : Type) [Field F] [Finite F] {I : Sector} :
    {B : Sector} → {n : ℕ} → Layout I B n → Input T F B n → Prop
  | leaf (B : Sector) (n : ℕ) (e : B ≤ I) : Built T F (.leaf B n e) (atom T F B n)
  | fork {B C J : Sector} {n : ℕ} {j : J ≤ I} {g : Shares B C J}
      {l : Layout I B n} {r : Layout I C n} {x : Input T F B n} {y : Input T F C n}
      {z : Input T F J (2*n)}
      (a : Built T F l x) (b : Built T F r y) (join : Joined I x y z) :
      Built T F (.fork J j g l r) z

theorem construct (T : Series u) (F : Type) [Field F] [Finite F]
    {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop) (t : Layout I B n) :
    ∃ z : Input T F B n, Built T F t z := by
  induction t with
  | leaf B n e => exact ⟨_,.leaf B n e⟩
  | fork J j g l r ih ik =>
    obtain ⟨x,a⟩ := ih
    obtain ⟨y,b⟩ := ik
    obtain ⟨z,f⟩ := form hc (inside l) (inside r) j x y
    exact ⟨z,.fork a b f⟩

end
end Erdos366.ReplaceGate
