import CT11Apply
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

/-- Index every occurrence, including repeated entries. -/
theorem occurrence (p : Plan A G tag c ε R₀ []) (order : List K)
    {m : Mark E A} (hm : m ∈ p.marks order) :
    ∃ (a : K) (z : {z // z ∈ expand (batch G) (R₀ a ++ [])}),
      m = p.mark a z ∧ z.val.1 ∈ R₀ a := by
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hm
  obtain ⟨z,_,hz⟩ := List.mem_map.mp ha
  refine ⟨a,z,hz.symm,?_⟩
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp z.property
  obtain ⟨i,_,hi⟩ := List.mem_map.mp h
  rw [← hi]
  simpa only [List.append_nil] using hr

theorem count_expand (b : ℕ) (l : List (Entry β E)) :
    (expand b l).length = l.length * b := by
  induction l with
  | nil => simp [expand]
  | cons r l ih =>
    unfold expand at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,
      ih,List.length_cons,Nat.add_mul,one_mul,add_comm]

theorem count_marks (p : Plan A G tag c ε R₀ []) (order : List K)
    (growth : Growth n G q ω tag ε R₀) :
    ((p.marks order).length:ℝ) ≤ order.length * (batch G:ℝ) * (G:ℝ)^n := by
  induction order with
  | nil => simp [Plan.marks]
  | cons a l ih =>
    unfold Plan.marks at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_attach,
      List.append_nil,count_expand,List.length_cons]
    push_cast
    have z := mul_le_mul_of_nonneg_right (growth.2 a).1
      (Nat.cast_nonneg (α := ℝ) (batch G))
    linarith only [z,ih]

theorem mass_marks (p : Plan A G tag c ε R₀ []) (order : List K)
    (hw : 0 < ω) (growth : Growth n G q ω tag ε R₀) :
    ((p.marks order).map fun m => m.I.mass).sum ≤
      (order.length * (batch G:ℝ) * ω) * (G:ℝ)^(2*n) := by
  have each : ∀ m ∈ p.marks order, m.I.mass ≤ ω * (G:ℝ)^n := by
    intro m hm
    obtain ⟨a,z,rfl,hz⟩ := occurrence p order hm
    exact ((growth.2 a).2 _ hz).1
  refine (Erdos366.RestoreGate.by_length (fun m => m.I.mass) (p.marks order) _ each).trans ?_
  refine (mul_le_mul_of_nonneg_right (count_marks p order growth)
    (show 0 ≤ ω * (G:ℝ)^n by positivity)).trans ?_
  rw [mul_comm 2 n, pow_mul]
  exact le_of_eq (by ring)

end
end Erdos366.MarkerFee
