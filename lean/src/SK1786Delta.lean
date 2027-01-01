import SK1598End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open WindowPrice
open scoped NumberField
set_option maxHeartbeats 650000
set_option maxRecDepth 11000
omit [IsGalois ℚ E]
variable {C : Type} [Fintype C] (sys : System E)
  (pr : Finset Nat.Primes) (l : ℕ) (r : Readings E C G)
  (B : Test E r.env) {e : ℝ}

theorem delta1786 (h : ∀ T : Test E r.env,
    sys.C.cost (r.background+T) ≤ sys.C.cost (r.background+B+T) ∧
    sys.C.cost (r.background+B+T) ≤ sys.C.cost (r.background+T)+e)
    (U V : Test E r.env) :
    |(sys.C.cost (r.background+B+U) - sys.C.cost (r.background+B+V)) / normalizer r -
      (sys.C.cost (r.background+U) - sys.C.cost (r.background+V)) / normalizer r| ≤
      e / normalizer r := by
  have h₀ : 0 < normalizer r := by
    unfold normalizer
    have ha := r.many
    have hm := r.out.mass_pos
    have hb := Erdos366.MarkerFee.batch_positive G
    positivity
  rw [← sub_div,abs_div, abs_of_pos h₀]
  apply div_le_div_of_nonneg_right _ h₀.le
  obtain ⟨a,b⟩ := h U
  obtain ⟨c,d⟩ := h V
  exact abs_le.mpr ⟨by linarith only [a,d],by linarith only [c,b]⟩

theorem prior1786 (h : ∀ T : Test E r.env,
    sys.C.cost (r.background+T) ≤ sys.C.cost (r.background+B+T) ∧
    sys.C.cost (r.background+B+T) ≤ sys.C.cost (r.background+T)+e) :
    |priorCost (swap1598 r (r.background+B)) sys pr l - priorCost r sys pr l| ≤
      e / normalizer r := by
  have k := delta1786 sys r B h (r.markers + prefixes r pr l) 0
  simp only [add_zero,← add_assoc] at k
  exact k

theorem inc1786 (h : ∀ T : Test E r.env,
    sys.C.cost (r.background+T) ≤ sys.C.cost (r.background+B+T) ∧
    sys.C.cost (r.background+B+T) ≤ sys.C.cost (r.background+T)+e)
    {D : Type} [Fintype D] (M : Matrix D C (𝓞 E)) (w : D → ℝ) :
    |increment (swap1598 r (r.background+B)) sys pr l M w - increment r sys pr l M w| ≤
      e / normalizer r := by
  let Q := (r.markers + prefixes r pr l) + ground r
  have k := delta1786 sys r B h (Q + extension r M w) Q
  simp only [Q,← add_assoc] at k
  exact k

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.delta1786
#print axioms Erdos366.Skeleton.Neutral.prior1786
#print axioms Erdos366.Skeleton.Neutral.inc1786
