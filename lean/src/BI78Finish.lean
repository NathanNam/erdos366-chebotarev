import BI78Transfer

namespace Erdos366.VectorGate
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

open NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice
open Erdos366.FreshGate (strip)

/-- Each place has its own residue field and integral length. A single
system and one zero-scale model are used throughout the product. -/
def Joint (T : Series u) (S : Shape) (d : ℝ) (J : Sector) :=
  ∀ (V : Type) [Fintype V] (F : V → Type) [∀ v, Field (F v)] [∀ v, Finite (F v)]
    (n : V → ℕ), (∀ v, 0 < n v) → (∀ v, 2^levels S ∣ n v) →
      (∃ z : ∀ v, Input T (F v) J (n v), Realized S d z) ∧
      ∀ z : ∀ v, Input T (F v) J (n v), Realized S d z →
        Bounds S d z ∧ Normalized S d z ∧
        ∀ h m : ℝ, 0 ≤ h → 0 < m → (∀ v, m ≤ n v) →
          Transfer (product z) (combinedAt z) h
            (h * J.mass * (1-rate S d m) * size F n)

theorem of_local {S : Shape} {d : ℝ} {J : Sector}
    (hc : 0 ≤ constant (reach (levels S)) (levels S))
    (a : ∀ n : ℕ, 0 < n → 2^levels S ∣ n → Convolution T S d J n) :
    Joint T S d J := by
  intro V _ F _ _ n hp hd
  have cv := fun v => a (n v) (hp v) (hd v)
  refine ⟨build_all F cv,fun z e => ?_⟩
  have b := joint_bounds cv hc e
  exact ⟨b,normalized b,transfer b⟩

/-- The zero-gradient field computation of Spectral 7.8 on independent
realizations, including the implication into the moving-tap quote. -/
theorem vector_system (K : Type) [Field K] [NumberField K] :
    ∃ P : WindowPrice.System K, (∃ Z : ScaledModel P.v₀ 0, Z.testPrice.SameTaps P.C) ∧
    ∀ S : Shape, 0 < constant (reach (levels S)) (levels S) ∧
      ∀ᶠ G : ℝ in atTop, ∀ (v : FinPlace K) (Z : ScaledModel v 0),
        Z.testPrice.SameTaps P.C → Joint Z.series S (offset G)
          (strip 0 ((offset G)^2/2) (by unfold offset; positivity)) := by
  obtain ⟨P,agree,f⟩ := one_system K
  refine ⟨P,agree,fun S => ⟨(f S).2.1,?_⟩⟩
  filter_upwards [(f S).2.2] with G e
  intro v Z same
  exact of_local (f S).2.1.le (e v Z same)

end
end Erdos366.VectorGate
