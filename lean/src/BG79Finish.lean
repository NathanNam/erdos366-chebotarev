import BG79Root

namespace Erdos366.ReplaceGate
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
open Erdos366.TapPrice Erdos366.GateExpansion
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.GateHeat
open Erdos366.Nested (Shares)
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {F : Type} [Field F] [Finite F] {n : ℕ}
    {g : Angle} {d h : ℝ} {I B C J : Sector}
open NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice
variable {K : Type} [Field K] [NumberField K]

/-- A real price system and a scale-zero model. The tree and all heights
come after the model. Only nonroot gates request a change of frame. -/
theorem one_frame (K : Type) [Field K] [NumberField K] :
    ∃ (P : WindowPrice.System K) (Z : ScaledModel P.v₀ 0),
      Z.testPrice.SameTaps P.C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/100 →
      ∃ (p : 0 < d^2/2) (g : Angle), let J := strip 0 (d^2/2) p
        ∃ (fit : Fits d J g) (sh : Shares g.left g.right J),
          ∀ (F : Type) [Field F] [Finite F] (n : ℕ)
            (l : Layout g.all g.left n) (r : Layout g.all g.right n),
          let t := Layout.fork J fit.inside sh l r
          (∃ z, Built Z.series F t z) ∧
          ∀ z, Built Z.series F t z → ∀ h : ℝ, 0 ≤ h →
            0 ≤ deficitAt z h ∧ deficitAt z h ≤ total Z.series F t h ∧
            ∀ c : ℝ, 0 ≤ c → moves Z.series F d c J.mass l → moves Z.series F d c J.mass r →
              deficitAt z h ≤ Asymptotic.const Z.U (weight t *
                allowance d c J.mass (Real.log (Nat.card F)) h (2*n)) := by
  obtain ⟨P⟩ := supply K
  obtain ⟨Z,eq⟩ := agreement P
  refine ⟨P,Z,eq,?_⟩
  intro d hp hd
  obtain ⟨p,g,fit,sh⟩ := layouts hp hd true
  refine ⟨p,g,fit,sh,?_⟩
  intro F _ _ n l r t
  obtain ⟨exist,all⟩ := tree_bound Z.series F (Z.tendsto_b.comp Z.tendsto_fst) t
  refine ⟨exist,fun z e h hh => ⟨(all z e h hh).1,(all z e h hh).2,?_⟩⟩
  intro c hc el er
  have sym : (strip 0 (d^2/2) p).lo = -(strip 0 (d^2/2) p).hi := by simp [strip]
  exact (compare_root (covered P Z eq) hp.le hc fit sym sh el er e hh).2

end
end Erdos366.ReplaceGate
