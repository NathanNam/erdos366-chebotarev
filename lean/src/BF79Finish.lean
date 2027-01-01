import BF79Local
import BF79Real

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

/-- One and the same family of pure tests in every matching model.
The extension, fragment and path do not depend on the tap height. -/
def Result (P : WindowPrice.System K) (d : ℝ) (J : Sector) (g : Angle)
    (n : ℕ) (F : Type) [Field F] [Finite F] : Prop :=
  ∃ τ : ℝ → Test K (Segre.env g n F),
    (∀ h : ℝ, 0 ≤ h → (τ h).Taps ∧
      0 ≤ h*J.mass*Real.log (Nat.card F)*(2*(n:ℝ)) - P.C.cost (τ h) ∧
      h*J.mass*Real.log (Nat.card F)*(2*(n:ℝ)) - P.C.cost (τ h) ≤
        h*J.mass*Real.log (Nat.card F)*(Real.sqrt (2*(n:ℝ))+72*d*(2*(n:ℝ)))) ∧
    ∀ (v : FinPlace K) (κ : ℝ) (Z : ScaledModel v κ), Z.testPrice.SameTaps P.C →
      ∃ (Q : Z.ι → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
        (Δ : Ctx Z.series Q) (l : ∀ i, Q i → (Bool × Fin n → F)) (b : Asymptotic Z.U)
        (y : ∀ i, Q i → Fin (2*n) → F),
        FreePath (entry Z.series g n F) Δ l b ∧ Follows Δ g.all J (fun i => padded ∘ l i) y ∧
        ∀ h : ℝ, 0 ≤ h →
          Δ.inc (Raw.tap (fun _ => up h)) y = Asymptotic.const Z.U (P.C.cost (τ h)) ∧
          Account J.mass h (Real.log (Nat.card F)) (2*(n:ℝ)) d (Δ.inc (Raw.tap (fun _ => up h)) y)

theorem single (P : WindowPrice.System K) {d : ℝ} {J : Sector} {g : Angle}
    (fit : Fits d J g) (n : ℕ) (F : Type) [Field F] [Finite F] : Result P d J g n F := by
  obtain ⟨τ,te⟩ := price_family P fit n F
  refine ⟨τ,fun h hh => ⟨(te h hh).1,(te h hh).2.2⟩,?_⟩
  intro v κ Z hz
  obtain ⟨Q,qf,qn,Δ,l,b,y,p,f,a⟩ :=
    uniform (covered P Z hz) fit (Z.tendsto_b.comp Z.tendsto_fst) n F
  refine ⟨Q,qf,qn,Δ,l,b,y,p,f,fun h hh => ⟨?_,a h hh⟩⟩
  exact (fragment_bill fit.inside p f h).symm.trans ((te h hh).2.1 v κ Z hz).symm

/-- Fixed local frame, independent inputs. True selects the root, false a re-centred node. -/
theorem fresh_gate (K : Type) [Field K] [NumberField K] :
    ∃ P : WindowPrice.System K, (∃ Z : ScaledModel P.v₀ 0, Z.testPrice.SameTaps P.C) ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/100 → ∀ r : Bool,
        let b := if r then d^2/2 else radius d
        ∃ (p : 0 < b) (g : Angle), Fits d (strip 0 b p) g ∧
          ∀ (n : ℕ) (F : Type) [Field F] [Finite F], Result P d (strip 0 b p) g n F := by
  obtain ⟨P⟩ := supply K
  refine ⟨P,agreement P,?_⟩
  intro d hp hd r
  obtain ⟨p,g,f⟩ := local_cases hp hd r
  exact ⟨p,g,f,fun n F _ _ => single P f n F⟩

end
end Erdos366.FreshGate
