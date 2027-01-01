import BM78Slope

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
open Erdos366.JointGate Erdos366.VectorGate Erdos366.RawPacket Erdos366.FreshGate
open Erdos366.QuotientTerm
open NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice

def Signed (T : Series u) (S : Shape) (δ : ℝ) (J : Sector) :=
  ∀ (V : Type) [Fintype V] (F : V → Type) [∀ v, Field (F v)] [∀ v, Fintype (F v)]
    (n : V → ℕ) (β : Type) [Fintype β] (tag : β → Sector) (d : β → V → ℕ)
    (s : Tree β Unit), Aligned S δ J n tag d s →
    ∀ {N : V → ℕ} {ι : Type} [Fintype ι] {A : β → Type} [∀ b, Fintype (A b)]
      {g : ∀ b, A b → (ι → ℤ)} {out : ∀ b, (ι → ℤ) → Words F (d b)}
      {φ : ∀ _ : α, (ι → ℤ) →+ RawRows F N} (code : Codes g d out),
      Pads u g out φ → (∀ v, n v ≤ N v) → ∀ h : ℝ, 0 ≤ h → ∀ q : List (Slot n),
      let W := 101/50 * J.mass * size F n
      Bound (request T tag ambient s code φ q h slope slopes) (W*h) (W*(levels S*δ))

/-- A common zero-gradient construction and signed-gradient control
on the very same scaled systems, lengths, codes and requests. -/
theorem signed_system (K : Type) [Field K] [NumberField K] :
    ∃ P : WindowPrice.System K, (∃ Z : ScaledModel P.v₀ 0, Z.testPrice.SameTaps P.C) ∧
    ∀ S : Shape, 0 < constant (reach (levels S)) (levels S) ∧
      ∀ᶠ G : ℝ in atTop, ∀ (v : FinPlace K) (Z : ScaledModel v 0),
        Z.testPrice.SameTaps P.C →
          let J := strip 0 ((offset G)^2/2) (by unfold offset; positivity)
          FieldLists Z.series S (offset G) J ∧ Signed Z.series S (offset G) J := by
  obtain ⟨P,same,h⟩ := joint_system K
  refine ⟨P,same,fun S => ⟨(h S).1,?_⟩⟩
  filter_upwards [(h S).2,eventually_small (levels S)] with G x y
  intro v Z hz J
  refine ⟨x v Z hz,?_⟩
  intro V _ F _ _ n β _ tag d s a N ι _ A _ g out φ code pad hn c hc q
  exact secant (Z.tendsto_b.comp Z.tendsto_fst) a y.1 y.2 rfl code pad hn hc q

end
end Erdos366.SupplyGate
