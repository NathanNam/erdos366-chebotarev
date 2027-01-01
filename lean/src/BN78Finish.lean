import BN78Return
import BN78Scale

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
open NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice
open Erdos366.JointGate Erdos366.VectorGate Erdos366.RawPacket Erdos366.QuotientTerm
open Erdos366.FreshGate

def Comparison (T : Series u) (S : Shape) (G C : ℝ) (J : Sector) :=
  ∀ (V : Type) [Fintype V] (F : V → Type) [∀ v, Field (F v)] [∀ v, Fintype (F v)]
    (n : V → ℕ), (∀ v, 0 < n v) → ∀ B : ℝ, 1 ≤ B → (∀ v, (n v:ℝ) ≤ B) →
    B ≤ (⌈Real.exp ((Real.log G)^2)⌉₊:ℝ) * G^C →
    ∀ (β : Type) [Fintype β] (tag : β → Sector) (d : β → V → ℕ) (s : Tree β Unit),
    Aligned S (offset G) J n tag d s →
    ∀ (P : ∀ v, PlaceData (F v)) (A : AlphabetData P d) (h : ℝ), 0 ≤ h →
      (∀ q : List (Slot n),
        Together (quotientPrice T tag s A q h) (fieldPrice T F tag d s q h)
          (4 * 2^levels S * h * B)) ∧
      ∀ b e w c : ℝ, 0 < b → 0 < c → size F n = b*e*w → (∀ v, c*b ≤ n v) →
        Lower T tag s A n h
          (b*J.mass*(h*e*w*(1-rate S (offset G) (c*b)-penalty (levels S) (offset G) B)))

/-- One scaled system, uniformly for fixed shape and polynomial loss
exponent. The hypotheses on the rings and alphabets are local. -/
theorem agreement_system (K : Type) [Field K] [NumberField K] :
    ∃ P : WindowPrice.System K, (∃ Z : ScaledModel P.v₀ 0, Z.testPrice.SameTaps P.C) ∧
    ∀ (S : Shape) (C : ℝ), ∀ᶠ G : ℝ in atTop, ∀ (v : FinPlace K) (Z : ScaledModel v 0),
        Z.testPrice.SameTaps P.C →
          let J := strip 0 ((offset G)^2/2) (by unfold offset; positivity)
          FieldLists Z.series S (offset G) J ∧ Comparison Z.series S G C J := by
  obtain ⟨P,y,m⟩ := Erdos366.SupplyGate.signed_system K
  refine ⟨P,y,fun S C => ?_⟩
  filter_upwards [(m S).2,eventually_small (levels S),eventual_budget (levels S) C]
    with G x hp small
  intro v Z ok J
  obtain ⟨lists,sg⟩ := x v Z ok
  refine ⟨lists,?_⟩
  intro V _ F _ _ n hn B hb top lim β _ tag d s a R A h hh
  have tiny := small B hb lim
  have hc := Z.tendsto_b.comp Z.tendsto_fst
  constructor
  · intro q
    rw [← cutoff_eq _ hb]
    exact tail_prices Z.series hc a hp.1 hp.2 rfl hn hb top tiny hh A q
  · intro b e w c bp cp eq len
    have div (v : V) : 2 ^ levels S ∣ n v := by
      obtain ⟨l,z,_⟩ := a.2.2.2 v
      rw [← z,shape_depth]
      exact halves (plan l)
    exact return_price lists sg hc a hp.1 hp.2 rfl hn hb top tiny hh A
      (full n) (by simp [full]) div bp cp eq len

end
end Erdos366.AgreeGate
