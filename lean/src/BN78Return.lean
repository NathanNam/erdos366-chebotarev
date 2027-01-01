import BN78Zero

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

def penalty (D : ℕ) (δ B : ℝ) := 404/25 * 2^D * D * δ * B

theorem cutoff_eq (D : ℕ) (hb : 1 ≤ B) (h : ℝ) :
    cutoff D B h = 4 * 2^D * h * B := by
  have : 0 < B := by linarith
  unfold cutoff reserve
  field_simp
  ring

def Lower (T : Series u) (tag : β → Sector) (s : Tree β Unit) (A : AlphabetData P d)
    (n : V → ℕ) (h low : ℝ) :=
  (∃! p, Whole T tag s A n h p) ∧
  ∀ p, Whole T tag s A n h p → Asymptotic.const u low ≤ p

/-- Return to one unshifted quotient tap. The only estimates supplied
by the system are the previous field-list results at and away from zero. -/
theorem return_price (lists : FieldLists T S δ J) (sg : Erdos366.SupplyGate.Signed T S δ J)
    {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (a : Aligned S δ J n tag d s)
    (hd : 0 < δ) (ht : δ ≤ threshold (levels S))
    (r : J = Erdos366.FreshGate.strip 0 (halfWidth δ) (by unfold halfWidth; positivity))
    (hn : ∀ v, 0 < n v) (hb : 1 ≤ B) (top : ∀ v, (n v:ℝ) ≤ B)
    (tiny : allowance (levels S) δ ≤ reserve (levels S) B / 2) (hh : 0 ≤ h)
    (A : AlphabetData P d) (q : List (Slot n))
    (cover : ∀ i, i ∈ q) (div : ∀ v, 2 ^ levels S ∣ n v)
    {b e w c : ℝ} (bp : 0 < b) (cp : 0 < c)
    (eq : size F n = b*e*w) (len : ∀ v, c*b ≤ n v) :
    Lower T tag s A n h (b*J.mass*(h*e*w*(1-rate S δ (c*b)-penalty (levels S) δ B))) := by
  obtain ⟨_,_,x⟩ := (lists V F n hn div).2 β tag d s a
  obtain ⟨_,_,_,_,all⟩ := x h b e w c hh bp cp eq len
  have o := (all.1 (alphabet F d) (padded F d n u) (fun _ => le_rfl)
    q cover Erdos366.SupplyGate.slope Erdos366.SupplyGate.slopes).1
  have t := tail_prices T hc a hd ht r hn hb top tiny hh A q
  have price := sg V F n β tag d s a (alphabet F d) (padded F d n u)
    (fun _ => le_rfl) h hh q
  have low := price.2.2.2 _ _ _ (cut_bounds hb hh tiny).1 t.1 t.2.2.1 o
  have zz := zero_iff T tag s A hn q cover h
  constructor
  · obtain ⟨p,v,j⟩ := t.1.1 0
    exact ⟨p,(zz p).mp v,fun y hy => j y ((zz y).mpr hy)⟩
  intro p hp
  have e₀ := low p ((zz p).mpr hp)
  rw [eq,cutoff_eq _ hb] at e₀
  refine (Asymptotic.const_le.mpr (le_of_eq ?_)).trans e₀
  unfold penalty
  ring

end
end Erdos366.AgreeGate
