import BA78Margin


namespace Erdos366.MatchCarry
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval
open Erdos366.GuardShift

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ Δ Ξ : Ctx T P} {Λ : Ctx T Q} {Ω : Ctx T D}
    {t : ℝ}
variable {G : α → Type}

/-- A lower or higher term is supplied at an interpolation with certified
weights. One witness per term suffices, for example a minimizing path. -/
def Discard (Γ : Ctx T P) (h s Z x : ℝ) (v : ∀ i, P i → G i) :=
  ∃ (ι : Type) (_ : Fintype ι) (c w : ι → ℝ) (n : ι → ℕ) (j : ℕ) (K B ε ρ : ℝ),
    Conditions c w n j K B ε ρ ∧ s = 1 - (j:ℝ)/K ∧ ε ≤ ρ ∧ h ≤ (ρ-ε)*Z ∧
    Γ.At (fun _ => up (|x| + ∑ i, w i * raised x K B (c i) (n i))) v

variable {h s Z x : ℝ} {v : ∀ i, P i → G i}

theorem discard_at (hz : 0 ≤ Z) (hx : Z ≤ x) (e : Discard Γ h s Z x v) :
    Γ.At (fun _ => up (h + (s - 1)*x + |x|)) v := by
  obtain ⟨ι,_,c,w,n,j,K,B,ε,ρ,t,rfl,ep,eh,atv⟩ := e
  apply atv.cool
  refine Eventually.of_forall fun _ _ => ?_
  simp only [temp_up]
  have hm := margin (hz.trans hx) t
  linarith only [hm,eh,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ep)]

variable [∀ i, AddCommGroup (G i)]
theorem stock_sum {a : ℝ} (l : List (∀ i, P i → G i))
    (hs : ∀ f ∈ l, Γ.At (fun _ => up a) f) :
    Γ.At (fun _ => up a) l.sum := by
  induction l with
  | nil => exact Γ.at_const _ (fun i => (0 : G i))
  | cons f l ih =>
    rw [List.sum_cons]
    have p := (hs f List.mem_cons_self).pair (ih fun g hg => hs g (List.mem_cons_of_mem _ hg))
    exact p.map (fun _ t => t.1 + t.2)

end
end Erdos366.MatchCarry
