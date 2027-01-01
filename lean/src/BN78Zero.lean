import BN78Whole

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

open Erdos366.TapPrice Erdos366.Projection

/-- A single ordinary tap on the product of full local quotients over
the unshifted independent word context. -/
def Whole (T : Series u) (tag : β → Sector) (s : Tree β Unit) (A : AlphabetData P d)
    (n : V → ℕ) (h : ℝ) (p : Asymptotic u) :=
  ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
    (Γ : Ctx T Q) (j : ∀ i, Q i → ∀ b, Words F (d b)) (b : Asymptotic u)
    (y : ∀ i, Q i → Batch P n),
    FreePath (motion T tag F d 0) Γ j b ∧
    Stable Γ ambient (mult P n) (pull (inputs (fun _ => table A n)
      (ports (basisCode F d)) (fun _ => decode (alphabet F d))) j) s y ∧
    p = Erdos366.ReplaceGate.charge Γ y h

theorem zero_iff (T : Series u) (tag : β → Sector) (s : Tree β Unit) (A : AlphabetData P d)
    (hn : ∀ v, 0 < n v) (q : List (Slot n)) (cover : ∀ i, i ∈ q) (h : ℝ) (p : Asymptotic u) :
    quotientPrice T tag s A q h 0 p ↔ Whole T tag s A n h p := by
  have eq : warm T tag F d |(0:ℝ)| 0 = motion T tag F d 0 := by
    unfold warm
    simp only [abs_zero,up_zero]
    exact Ctx.shift_zero _
  have y0 : heights h (Erdos366.SupplyGate.slope (n := n)) 0 |(0:ℝ)| = fun _ => h := by
    funext i
    simp [heights]
  unfold quotientPrice Erdos366.GuardShift.Quote Erdos366.SharedEval.Reads ProjectedQuote Whole
  rw [eq]
  constructor
  · rintro ⟨Q,_,_,Γ,j,b,y,f,r,e⟩
    refine ⟨Q,_,_,Γ,j,b,y,f,r,?_⟩
    rw [← full_price hn q cover Γ y h]
    simpa only [y0,menu,Erdos366.DigitMotion.targets,joint,asks,List.map_map,
      Function.comp_def,sendRequest,point,tapTest,ticket] using e
  · rintro ⟨Q,_,_,Γ,j,b,y,f,r,e⟩
    refine ⟨Q,_,_,Γ,j,b,y,f,r,?_⟩
    rw [← full_price hn q cover Γ y h] at e
    simpa only [y0,menu,Erdos366.DigitMotion.targets,joint,asks,List.map_map,
      Function.comp_def,sendRequest,point,tapTest,ticket] using e

end
end Erdos366.AgreeGate
