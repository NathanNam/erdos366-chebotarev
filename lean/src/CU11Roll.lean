import CU11Widths
namespace Erdos366.MarkerFee
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
open scoped Classical BigOperators
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Tensor
open Module Erdos366.FixedTaps WindowPrice
open Erdos366.BillIdentity Erdos366.PacketFamily
open Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.LeafScale
open Erdos366.ShadowGate Erdos366.RestoreGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {E X β K : Type} [Field E] [NumberField E]
    {G n q : ℕ} {A : Env X} {R₀ : K → List (Entry β E)}
    {tag : β → Sector} {c : β → ℝ} {ε ω M H w : ℝ}

theorem reindex {D V : Type} {l l' : List D} (e : l = l')
    (f : {z // z ∈ l} → V) (g : {z // z ∈ l'} → V)
    (agree : ∀ z (hz : z ∈ l) (hz' : z ∈ l'), f ⟨z,hz⟩ = g ⟨z,hz'⟩) :
    l.attach.map f = l'.attach.map g := by
  subst l'
  exact List.map_congr_left fun z _ => agree z.val z.property z.property

variable {R : List (Entry β E)} {Y : Type} {B : Env Y} {j : Y → X}

theorem reset_widths (h : Widths G R₀ R c ε) :
    Widths G (fun a => R₀ a ++ R) [] c ε := by
  simpa only [Widths,List.append_nil] using h

variable [Fintype β]

/-- A new list is the next old list, including order, repeated
entries, all conjugated coordinate maps and marker tops. -/
theorem reset_marks (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
    (loc : B.Local A j) (pos : ∀ l, 0 < c l)
    (width : Widths G R₀ R c ε)
    (nextWidth : Widths G (fun a => R₀ a ++ R) [] c ε)
    (order : List K) :
    (Erdos366.TwoCuts.plan ds loc pos width).marks order =
    (Erdos366.TwoCuts.plan ds loc pos nextWidth).marks order := by
  unfold Plan.marks
  apply congrArg (fun f => List.flatMap f order)
  funext a
  refine reindex ?_ _ _ ?_
  · rw [List.append_nil]
  · intro z hz hz'
    rfl

end
end Erdos366.MarkerFee
