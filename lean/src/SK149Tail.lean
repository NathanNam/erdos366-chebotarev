import SK147End
import SK139Frame

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8100

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

variable (b : Stage d)

/-- Keep D before t, and the threshold for U before the calibrated sequence. -/
def OnTail (Q : (Option S → ℝ) → ℝ → WindowPrice.System E → (∀ G : ℕ, Plan d G) → Prop) : Prop :=
  ∃ D : ℝ, ∀ t : Option S → ℝ, gaps d b D t →
    ∃ U₀ : ℝ, ∀ U : ℝ, U₀ < U → high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G),
      calibrated d b U sys q → Q t U sys q

theorem OnTail.join {A B : (Option S → ℝ) → ℝ → WindowPrice.System E →
      (∀ G : ℕ, Plan d G) → Prop}
    (ha : OnTail d b A) (hb : OnTail d b B) :
    OnTail d b (fun t U sys q => A t U sys q ∧ B t U sys q) := by
  obtain ⟨D₁,h₁⟩ := ha
  obtain ⟨D₂,h₂⟩ := hb
  refine ⟨max D₁ D₂, fun t ht => ?_⟩
  have low : ∀ D ≤ max D₁ D₂, gaps d b D t := by
    intro D hD i z hz
    exact ⟨lt_of_le_of_lt hD (ht i z hz).1, (ht i z hz).2⟩
  obtain ⟨U₁,f⟩ := h₁ t (low D₁ (le_max_left _ _))
  obtain ⟨U₂,g⟩ := h₂ t (low D₂ (le_max_right _ _))
  refine ⟨max U₁ U₂, fun U hu hi sys q hq =>
    ⟨f U (max_lt_iff.mp hu).1 hi sys q hq, g U (max_lt_iff.mp hu).2 hi sys q hq⟩⟩

def Prior : Prop := OnTail d b fun _ _ sys q =>
  ∀ p, p ∈ b.pr → ∀ v : PPlace E p.val, priorEstimate d b sys q p v
def Exchange : Prop := OnTail d b fun t U _ q =>
  ∀ p, ∀ hp : p ∈ b.pr, ∀ v : PPlace E p.val, rowTail d b t U p v q hp
def Cold : Prop := OnTail d b fun t U sys q =>
  ∀ p, p ∈ b.pr → ∀ v : PPlace E p.val, coldEstimate d b t U sys q p v
def ZeroChange : Prop := OnTail d b fun t U sys q => changeAtZero d b t U sys q
def Old : Prop := OnTail d b fun _ _ sys q => oldEstimate d b sys q
def Price : Prop := OnTail d b fun t U sys q => priceEstimate d b t U sys q
def Fee : Prop := OnTail d b fun _ _ _ q => feeEstimate d q

theorem sameTail (ha : Prior d b) (hb : Exchange d b) (hc : Cold d b)
    (hz : ZeroChange d b) (ho : Old d b) (hp : Price d b) (hf : Fee d b) :
    rowBounds d b := by
  obtain ⟨D,h⟩ := OnTail.join d b ha (OnTail.join d b hb (OnTail.join d b hc
    (OnTail.join d b hz (OnTail.join d b ho (OnTail.join d b hp hf)))))
  refine ⟨D,fun t ht => ?_⟩
  obtain ⟨u,f⟩ := h t ht
  refine ⟨u,fun U hu hi sys q hq => ?_⟩
  obtain ⟨a,c,e,z,o,r,s⟩ := f U hu hi sys q hq
  exact ⟨fun p h' v => ⟨a p h' v,c p h' v,e p h' v⟩,z,o,r,s⟩

end
end Erdos366.Skeleton.Neutral
