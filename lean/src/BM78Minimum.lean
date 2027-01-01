import BM78Tilt

namespace Erdos366.SupplyGate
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
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.CascadeGate
open Erdos366.GateExpansion Erdos366.BinaryGate Erdos366.JointGate
open Erdos366.GateHeat hiding ambient
open Erdos366.FreshGate (ambient)
variable {W : World T} {B C J : Sector} {h z : ℝ} {n : ℕ}
    {F : Type} [Field F] [Finite F]

/-- Either every level is supplied (including an empty sum), or there
is an actual supported term at whose level the entire value is supplied. -/
def Level (p : ℝ → Prop) (f : ℝ → Prop) :=
  (∀ a, f a) ∨ ∃ a, p a ∧ f a

theorem mask_add_level {p : ℝ → Prop} (j : J ≤ ambient)
    {x y : W.Val (fun _ => F)}
    (a : Level p (fun r => Masked W ambient J r x))
    (b : Level p (fun r => Masked W ambient J r y)) :
    Level p (fun r => Masked W ambient J r (x+y)) := by
  rcases a with a|⟨u,hu,a⟩ <;> rcases b with b|⟨v,hv,b⟩
  · exact .inl fun r => mask_plus j (a r) (b r)
  · exact .inr ⟨v,hv,mask_plus j (a v) b⟩
  · exact .inr ⟨u,hu,mask_plus j a (b u)⟩
  · rcases le_total u v with e|e
    · exact .inr ⟨u,hu,mask_plus j a (cool_mask j e b)⟩
    · exact .inr ⟨v,hv,mask_plus j (cool_mask j e a) b⟩

theorem mask_list_level {p : ℝ → Prop} (j : J ≤ ambient)
    (f : ℕ → W.Val (fun _ => F)) (L : List ℕ)
    (a : ∀ k ∈ L, Level p (fun r => Masked W ambient J r (f k))) :
    Level p (fun r => Masked W ambient J r (L.map f).sum) := by
  induction L with
  | nil => exact .inl fun _ => ⟨0,by simp⟩
  | cons k L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact mask_add_level j (a k List.mem_cons_self) (ih fun i hi => a i (List.mem_cons_of_mem _ hi))

def Hot (W : World T) (l : Layout ambient J n) (h z : ℝ) (i : ℕ)
    (x : W.Val (fun _ => F)) :=
  W.Typed J x ∧ Level (Term h z l i) (fun a => W.At (up a) x)

theorem fragment_level {l : Layout ambient J n} {i : ℕ}
    {x y : W.Val (fun _ => F)} (j : J ≤ ambient)
    (a : Level (Term h z l i) (fun r => Masked W ambient J r x))
    (f : Fragment W ambient J x y) : Hot W l h z i y := by
  refine ⟨f.1,?_⟩
  rcases a with a|⟨v,p,b⟩
  · exact .inl fun r => fragment_heat j (a r) f
  · exact .inr ⟨v,p,fragment_heat j b f⟩

end
end Erdos366.SupplyGate
