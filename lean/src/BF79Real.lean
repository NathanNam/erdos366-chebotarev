import BF79System
import BF79Encode

namespace Erdos366.FreshGate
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
open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.GateExpansion
open NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice
variable {K : Type} [Field K] [NumberField K]

variable {g : Angle} {J : Sector} {d : ℝ}

/-- One pure-tap test measures the full padded product in every matching
lab. The same real number is obtained at all transfer places and scales. -/
theorem one_test (P : WindowPrice.System K) (j : J ≤ g.all) (n : ℕ)
    (F : Type) [Field F] [Finite F] (h : ℝ) (hh : 0 ≤ h) :
    ∃ τ : Test K (Segre.env g n F), τ.Taps ∧
      ∀ (v : FinPlace K) (κ : ℝ) (Z : ScaledModel v κ), Z.testPrice.SameTaps P.C →
        Asymptotic.const Z.U (P.C.cost τ) = bill Z.series g n F J h := by
  let p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F _⟩
  let := (ZMod.castHom (dvd_refl p) F).toAlgebra
  obtain ⟨τ,ht,hr⟩ := linear_test K p (Fin (2*n) → F)
    (A := Segre.env g n F) ⟨_,J,j⟩ padded (Segre.typed _) h
  refine ⟨τ,ht,?_⟩
  intro v κ Z hz
  rw [← hz ht]
  change Asymptotic.const Z.U (Asymptotic.st (τ.read Z).cost) = _
  rw [hr v κ Z,← padding Z.series j n F h]
  exact Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) (upper Z.series j n F hh)

/-- A real inequality for the exact cold price of the test. -/
theorem price_family (P : WindowPrice.System K) (fit : Fits d J g) (n : ℕ)
    (F : Type) [Field F] [Finite F] :
    ∃ τ : ℝ → Test K (Segre.env g n F), ∀ h, 0 ≤ h →
      (τ h).Taps ∧
      (∀ (v : FinPlace K) (κ : ℝ) (Z : ScaledModel v κ), Z.testPrice.SameTaps P.C →
        Asymptotic.const Z.U (P.C.cost (τ h)) = bill Z.series g n F J h) ∧
      0 ≤ h*J.mass*Real.log (Nat.card F)*(2*(n:ℝ)) - P.C.cost (τ h) ∧
      h*J.mass*Real.log (Nat.card F)*(2*(n:ℝ)) - P.C.cost (τ h) ≤
        h*J.mass*Real.log (Nat.card F)*(Real.sqrt (2*(n:ℝ))+72*d*(2*(n:ℝ))) := by
  choose τ ht he using fun t => one_test P fit.inside n F (max t 0) (le_max_right ..)
  obtain ⟨Z,hz⟩ := agreement P
  refine ⟨τ,fun t pt => ⟨ht t,?_,?_⟩⟩
  · simpa only [max_eq_left pt] using he t
  have a := deficit (covered P Z hz) fit n F pt
  unfold Account at a
  have e := he t P.v₀ 0 Z hz
  rw [max_eq_left pt] at e
  rw [← e,← map_sub, ← map_zero (Asymptotic.const Z.U), Asymptotic.const_le, Asymptotic.const_le] at a
  exact a

end
end Erdos366.FreshGate
