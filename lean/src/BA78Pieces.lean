import BA78Discard
import BA78Layer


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
variable {G : α → Type} [∀ i, AddCommGroup (G i)]
variable {H : α → Type} [∀ i, AddCommGroup (H i)]
    {x : ∀ i, P i → G i} {y : ∀ i, P i → H i} {a : ℝ}

/-- An arithmetic expansion of the two outputs. Each omitted term is a
full summand, never just its low residue. The surviving terms are shared. -/
def Pieces (Γ : Ctx T P) (h s Z u₀ : ℝ) (x : ∀ i, P i → G i) (y : ∀ i, P i → H i) :=
  ∃ (d : ∀ i, LastDigit (G i) (H i)) (omitList : List (∀ i, P i → G i))
    (keep : ∀ i, P i → List (G i)),
    (∀ f ∈ omitList, Discard Γ h s Z u₀ f) ∧
    (∀ i p, x i p = omitList.sum i p + ((keep i p).map (d i).scale).sum) ∧
    (∀ i p, y i p = ((keep i p).map (d i).cut).sum)

theorem pieces_cover {h s Z u₀ : ℝ} (hz : 0 ≤ Z) (hu : Z ≤ u₀)
    (ht : Pieces Γ h s Z u₀ x y) :
    Covered Γ (h + (s-1)*u₀ + |u₀|) x y := by
  obtain ⟨d,l,k,supply,hx,hy⟩ := ht
  refine ⟨fun i => top_digit (d i),fun i => top_injective (d i),?_⟩
  have eq : (x - fun i => top_digit (d i) ∘ y i) = l.sum := by
    funext i p
    change x i p - top_digit (d i) (y i p) = l.sum i p
    rw [hx,hy,top_sum,add_sub_cancel_right]
  rw [eq]
  exact stock_sum l fun f hf => discard_at hz hu (supply f hf)

end
end Erdos366.MatchCarry
