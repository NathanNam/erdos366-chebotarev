import BJ78Bound

namespace Erdos366.BinaryGate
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
open Erdos366.VectorGate Erdos366.FreshGate

/-- All directed positions of a single gate, and every short input
length. Neither a matched price nor a supplied realization is assumed. -/
def Binary (T : Series u) (d : ℝ) (J : Sector) :=
  (∃ B C, Placed d B C J) ∧
    ∀ B C, Placed d B C J → ∀ (F : Type) [Field F] [Fintype F],
      ∀ n : ℕ, 0 < n → Result T B C J F n d

theorem instantiate {d : ℝ} (a : Scale (reach 1) d)
    {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (sys : Joint T forkShape d (origin a)) :
    Binary T d (origin a) := by
  refine ⟨placement a,?_⟩
  intro B C p F _ _ n hn
  obtain ⟨z,j⟩ := form hc p.1.2.2.1 p.1.2.2.2 p.1.1 (atom T F B n) (atom T F C n)
  exact gate_bound sys p hn j

/-- One place, one actual multiplication, both normalized bounds at
gradient zero. Uniform in all complete lists and all padded input codes. -/
theorem binary_system (K : Type) [Field K] [NumberField K] :
    ∃ P : WindowPrice.System K, (∃ Z : ScaledModel P.v₀ 0, Z.testPrice.SameTaps P.C) ∧
      ∀ᶠ G : ℝ in atTop, ∀ (v : FinPlace K) (Z : ScaledModel v 0),
        Z.testPrice.SameTaps P.C → Binary Z.series (offset G)
          (strip 0 ((offset G)^2/2) (by unfold offset; positivity)) := by
  obtain ⟨P,agree,w⟩ := vector_system K
  refine ⟨P,agree,?_⟩
  filter_upwards [eventually_small 1,(w forkShape).2] with G e a
  intro v Z hz
  exact instantiate (scales 1 e.1 e.2) (Z.tendsto_b.comp Z.tendsto_fst) (a v Z hz)

end
end Erdos366.BinaryGate
