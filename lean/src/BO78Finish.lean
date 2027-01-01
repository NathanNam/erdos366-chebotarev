import BO78Application
import BO78Approx
import BO78Section
import BO78Valuation

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open scoped Classical
open Erdos366.AgreeGate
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
open Erdos366.FreshGate
open NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice

def Prepared {O V : Type} [CommRing O] [Fintype V] {b : ℕ} (A : Sites O V b) :=
  (∀ v, IsDiscreteValuationRing (localData A v).O ∧ Irreducible (localData A v).t) ∧
  (∀ n : V → ℕ, Function.Surjective (reduction A n) ∧
    Real.log (Nat.card (Batch (localData A) n)) = size (fields A) n) ∧
  ∀ (β : Type) (d : β → V → ℕ), ∃ L : β → Set (Fin b → O), Labels A (fun _ => 1) L d

/-- Simultaneous choice, independent of all the digit lengths and tree data. -/
theorem prepare (E : Type) [Field E] [NumberField E] (s : Finset (FinPlace E))
    (b : ℕ) (hb : 0 < b) :
    ∃ (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ), Prepared (actual s hb δ h) := by
  obtain ⟨δ,h⟩ := common_step s
  have sur := actual_onto s hb δ h
  refine ⟨δ,h,fun v => ?_,fun n => ⟨sur n,log_card _ n⟩,fun β d =>
    raw_letters (actual s hb δ h) sur d⟩
  have hp := (actual s hb δ h).unitStep v
  exact ⟨extension_dvr hb hp,uniformizer hb hp⟩

def Arithmetic (T : Series u) (S : Shape) (G C : ℝ) (J : Sector)
    {O V : Type} [CommRing O] [Fintype V] {b : ℕ} (A : Sites O V b) :=
  ∀ (n : V → ℕ), (∀ v, 0 < n v) → ∀ B : ℝ, 1 ≤ B → (∀ v, (n v:ℝ) ≤ B) →
    B ≤ (⌈Real.exp ((Real.log G)^2)⌉₊:ℝ) * G^C →
    ∀ (β : Type) [Fintype β] (tag : β → Sector) (d : β → V → ℕ) (s : Tree β Unit),
    Aligned S (offset G) J n tag d s →
    ∀ (M : β → Matrix (Fin b) (Fin b) O) (L : β → Set (Fin b → O))
      (a : Labels A M L d) (h : ℝ), 0 ≤ h → Bounds T S G J tag s n h B a

/-- The arithmetic field E may differ from the system's ground field.
Neither bounded representatives nor height estimates are asserted. -/
theorem ring_system (K : Type) [Field K] [NumberField K] :
    ∃ P : WindowPrice.System K, (∃ Z : ScaledModel P.v₀ 0, Z.testPrice.SameTaps P.C) ∧
    ∀ (S : Shape) (C : ℝ), ∀ᶠ G : ℝ in atTop, ∀ (v : FinPlace K) (Z : ScaledModel v 0),
      Z.testPrice.SameTaps P.C →
      let J := strip 0 ((offset G)^2/2) (by unfold offset; positivity)
      (∀ (O V : Type) [CommRing O] [Fintype V] (b : ℕ) (A : Sites O V b),
        Arithmetic Z.series S G C J A) ∧
      ∀ (E : Type) [Field E] [NumberField E] (s : Finset (FinPlace E))
        (b : ℕ) (hb : 0 < b), ∃ (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ),
          Prepared (actual s hb δ h) ∧ Arithmetic Z.series S G C J (actual s hb δ h) := by
  obtain ⟨P,y,f⟩ := agreement_system K
  refine ⟨P,y,fun S C => ?_⟩
  filter_upwards [f S C] with G bound
  intro v Z ok J
  have cmp := (bound v Z ok).2
  have w (O V : Type) [CommRing O] [Fintype V] (b : ℕ) (A : Sites O V b) :
      Arithmetic Z.series S G C J A := by
    intro n hn B hb top lim β _ tag d s q M L a h hh
    exact matrix_price cmp hn hb top lim q a hh
  refine ⟨w,?_⟩
  intro E _ _ s b hb
  obtain ⟨δ,h,a⟩ := prepare E s b hb
  exact ⟨δ,h,a,w _ _ b _⟩

end
end Erdos366.RingGate
