import BN78Match

namespace Erdos366.AgreeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}
open Erdos366.JointGate Erdos366.VectorGate Erdos366.RawPacket Erdos366.QuotientTerm
open Erdos366.BinaryGate Erdos366.DigitMotion 
open Erdos366.FreshGate (ambient)
variable {V β : Type} {F : V → Type} [∀ v, Field (F v)]
    {P : ∀ v, PlaceData (F v)} {n : V → ℕ} {d : β → V → ℕ}
variable [Fintype V] [Fintype β] [∀ v, Fintype (F v)]
    {tag : β → Sector} {s : Tree β Unit} {S : Shape} {J : Sector} {δ B h : ℝ}
open Erdos366.GuardShift

def Together (f g : ℝ → Asymptotic u → Prop) (Z : ℝ) :=
  Curve f ∧ Curve g ∧ Erdos366.GuardShift.Matches f g Z ∧
  ∀ z, Z ≤ z → ∀ p, f z p ↔ g z p

/-- Prices exist and agree in both directions, on the entire half-line.
No coverage, sorting or distinctness premise on the reading list. -/
theorem tail_prices (T : Series u) {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (a : Aligned S δ J n tag d s)
    (hd : 0 < δ) (ht : δ ≤ threshold (levels S))
    (r : J = Erdos366.FreshGate.strip 0 (halfWidth δ) (by unfold halfWidth; positivity))
    (hn : ∀ v, 0 < n v) (hb : 1 ≤ B) (top : ∀ v, (n v:ℝ) ≤ B)
    (tiny : allowance (levels S) δ ≤ reserve (levels S) B / 2) (hh : 0 ≤ h)
    (A : AlphabetData P d) (q : List (Slot n)) :
    Together (quotientPrice T tag s A q h) (fieldPrice T F tag d s q h)
      (cutoff (levels S) B h) := by
  have c := curves (T := T) hc a A q h
  have step {z : ℝ} (hz : cutoff (levels S) B h ≤ z) := agreement T hc a hd ht r hn hb top tiny hh A q hz
  refine ⟨c.1,c.2,step le_rfl,?_⟩
  intro z hz p
  have f := step hz z
  refine ⟨fun e => f p (.inl rfl) e,?_⟩
  intro e
  obtain ⟨x,k,_⟩ := c.1.1 z
  obtain ⟨y,_,unique⟩ := c.2.1 z
  have eq := (unique x (f x (.inl rfl) k)).trans (unique p e).symm
  rwa [← eq]

end
end Erdos366.AgreeGate
