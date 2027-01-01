import BL78Layout
import BL78Every

namespace Erdos366.JointGate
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

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate Erdos366.RecursiveGate
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.VectorGate

variable {V β : Type} [Fintype V] [Fintype β] {F : V → Type}
    [∀ v, Field (F v)] [∀ v, Fintype (F v)] {I J : Sector}
    {tag : β → Sector} {d : β → V → ℕ} {s : Tree β Unit} {n N : V → ℕ}

open Erdos366.FreshGate (ambient)
variable {δ : ℝ} {S : Shape}

def FieldLists (T : Series u) (S : Shape) (δ : ℝ) (J : Sector) :=
  ∀ (V : Type) [Fintype V] (F : V → Type) [∀ v, Field (F v)] [∀ v, Fintype (F v)]
    (n : V → ℕ), (∀ v, 0 < n v) → (∀ v, 2^levels S ∣ n v) →
    (∃ (β : Type) (_ : Fintype β) (tag : β → Sector) (d : β → V → ℕ)
      (s : Tree β Unit), Aligned S δ J n tag d s) ∧
    ∀ (β : Type) [Fintype β] (tag : β → Sector) (d : β → V → ℕ)
      (s : Tree β Unit), Aligned S δ J n tag d s →
      ∃ z : ∀ v, Input T (F v) J (n v), Realized S δ z ∧
        ∀ h b e w a : ℝ, 0 ≤ h → 0 < b → 0 < a →
          size F n = b*e*w → (∀ v, a*b ≤ n v) →
          ∃ y : ℝ, h*e*w*(1-rate S δ (a*b)) ≤ y ∧ y ≤ h*e*w ∧
            (∑ v, charge (z v).ctx (z v).val h) = Asymptotic.const u (b*J.mass*y) ∧
            AllLists T F tag d ambient s n h
              (b*J.mass*(h*e*w*(1-rate S δ (a*b)))) (b*J.mass*y)

theorem field_lists {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (sys : Joint T S δ J) : FieldLists T S δ J := by
  intro V _ F _ _ n hn hd
  refine ⟨common_layout sys n hd,?_⟩
  intro β _ tag d s hs
  obtain ⟨_,hl,ho,layouts⟩ := hs
  choose l shapeS dir idx using layouts
  choose z made using fun v => construct T (F v) hc (l v)
  have rz : Realized S δ z := fun v => ⟨l v,shapeS v,dir v,made v⟩
  refine ⟨z,rz,?_⟩
  intro h b e w a hh hb ha eq len
  obtain ⟨y,_,price,lo,hi⟩ := ((sys V F n hn hd).2 z rz).2.1 h b e w a hh hb ha eq len
  exact ⟨y,lo,hi,(place_sum z h).symm.trans price,all_lists hl ho idx made price
    (mul_le_mul_of_nonneg_left lo (mul_pos hb J.mass_pos).le)⟩

end
end Erdos366.JointGate
