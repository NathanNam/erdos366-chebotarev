import CY11Rates
import CY11Tile

namespace Erdos366.UniformStep
open Erdos366.DigitLifts Erdos366.SourceCost

noncomputable section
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


variable {β E : Type} [Field E] [NumberField E] {G p : ℕ}
  {R : List (Entry β E)} {c : β → ℝ} {l : β} {g : Gal(E/ℚ)}

/-- The one-piece run uses a split prime just above the specified length. -/
def Single (G p : ℕ) (R : List (Entry β E)) (l : β) (g : Gal(E/ℚ)) : Prop :=
  ∃ r, pieces R l g = [r] ∧ width r ≤ Real.log p ∧ Real.log p ≤ width r + grain G

theorem single_cover (hp : 0 < Real.log p) (hl : 1 ≤ Real.log G)
    (pos : ∀ i, 0 < c i) (h : Single G p R l g) :
    nominal R l g ≤ Real.log p ∧ CoversCircle p R c (pad G) l g := by
  obtain ⟨r,one,lo,hi⟩ := h
  have mem : r ∈ pieces R l g := by rw [one]; simp
  obtain ⟨hr,h₁,h₂⟩ := piece_mem.mp mem
  refine ⟨?_,?_⟩
  · rw [piece_total,one,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact lo
  intro x
  obtain ⟨n,u,v⟩ := period_translate hp (Real.log (bottom c (pad G) r)) x
  refine ⟨n,r,hr,h₁,h₂,u,?_⟩
  obtain ⟨a,b⟩ := log_edges pos r (pad G)
  linarith only [a,b,hi,v,pad_pos G,grain_le hl]

/-- At each used pair, allow either a displaced exact tiling or one short piece.
No nominal-sum inequality or circular coverage is part of this definition. -/
def Placed (G p : ℕ) (R : List (Entry β E)) :=
  ∀ l, ∀ g ∈ used R l, Completion (Real.log p) (pad G) R l g ∨ Single G p R l g

theorem placement (hp : p.Prime) (hl : 1 ≤ Real.log G)
    (pos : ∀ i, 0 < c i) (placed : Placed G p R) :
    (∀ l, ∀ g ∈ used R l, nominal R l g ≤ Real.log p + 0) ∧
    ∀ l, ∀ g ∈ used R l, CoversCircle p R c (pad G) l g := by
  have h : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have both (l : β) (g : Gal(E/ℚ)) (hg : g ∈ used R l) :
      nominal R l g ≤ Real.log p ∧ CoversCircle p R c (pad G) l g := by
    rcases placed l g hg with h₁|h₁
    · obtain ⟨e,cov⟩ := completion h (pad_pos G).le pos h₁
      exact ⟨e.le,cov⟩
    · exact single_cover h hl pos h₁
  exact ⟨fun l g hg => by rw [add_zero]; exact (both l g hg).1,fun l g hg => (both l g hg).2⟩

end
end Erdos366.UniformStep
