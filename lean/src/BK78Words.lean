import BK78Tags

namespace Erdos366.RecursiveGate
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

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate
open Erdos366.RawPacket Erdos366.DigitMotion

variable {β γ ρ : Type} [Fintype β] [Fintype γ] [Fintype ρ]

abbrev Board (F : Type) (m : β → ℕ) := ∀ b, Letter F (m b)

abbrev surface (T : Series u) (F : Type) [Field F] [Fintype F]
    (tag : β → Sector) (m : β → ℕ) :=
  warm T tag (fun _ : Unit => F) (fun b _ => m b) |(0:ℝ)| 0

def separate (F : Type) (m : ρ → ℕ) (e : (β ⊕ γ) ≃ ρ) :
    Board F m ≃ (Board F (m ∘ left e) × Board F (m ∘ right e)) :=
  (e.piCongrLeft (fun b => Letter F (m b))).symm.trans
    (Equiv.sumPiEquivProdPi (fun b => Letter F (m (e b))))

theorem divide (T : Series u) (F : Type) [Field F] [Fintype F]
    (tag : ρ → Sector) (m : ρ → ℕ) (e : (β ⊕ γ) ≃ ρ) :
    ((surface T F (tag ∘ left e) (m ∘ left e)).prod
      (surface T F (tag ∘ right e) (m ∘ right e))).Iso (surface T F tag m)
        (fun _ => separate F m e) := by
  unfold surface warm
  simp only [abs_zero,up_zero,show (fun _ : α => (0 : Plane)) = 0 from rfl,
    Ctx.shift_zero,base_motion]
  rw [← Ctx.base_prod]
  refine ⟨.of_forall fun _ I x y => ?_,.of_forall fun _ => ?_⟩
  · constructor
    · intro h
      exact ⟨fun b => h (left e b),fun b => h (right e b)⟩
    · rintro ⟨l,r⟩ b
      obtain ⟨c,rfl⟩ := e.surjective b
      cases c with
      | inl k => exact l k
      | inr k => exact r k
  · rw [Ctx.base_b,Ctx.base_b,Body.comap_tap]
    exact le_antisymm (Body.tap_mono _ _ fun _ _ h => (separate F m e).injective h)
      (Body.tap_mono _ _ fun _ _ h => congrArg (separate F m e) h)

def onlyOne (F : Type) (n : ℕ) : (Unit → Letter F n) ≃ Vec n F where
  toFun w := w () ()
  invFun x _ _ := x
  left_inv _ := rfl
  right_inv _ := rfl

theorem single (T : Series u) (F : Type) [Field F] [Fintype F] (B : Sector) (n : ℕ) :
    (factor T B n F).Iso (surface T F (fun _ : Unit => B) (fun _ => n))
      (fun _ => onlyOne F n) := by
  unfold surface warm factor
  rw [abs_zero,up_zero,show (fun _ : α => (0 : Plane)) = 0 from rfl,
    Ctx.shift_zero,base_motion]
  refine ⟨.of_forall fun _ I x y => ?_,.of_forall fun _ => ?_⟩
  · exact ⟨fun h a => funext fun j => h () () j a,
      fun h _ _ j a => congrFun (h a) j⟩
  · rw [Ctx.base_b,Ctx.base_b,Body.comap_tap]
    exact le_antisymm (Body.tap_mono _ _ fun _ _ h => (onlyOne F n).injective h)
      (Body.tap_mono _ _ fun _ _ h => congrArg (onlyOne F n) h)

end
end Erdos366.RecursiveGate
