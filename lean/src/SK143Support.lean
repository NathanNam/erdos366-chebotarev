import SK143Small
import SK143Contacts
import SK143Prefix

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)

/-- The determinant product formula is separate. The finite place
weights, contacts and prefix log have already been summed. -/
def determinantSum : Prop := weighted E b.pr (graphNu d b) = graphLog d b

def localTarget (G : ℕ) : ℝ :=
  leafTotal d + rTotal d * logPrefix d b G + graphLeft d b -
    graphLog d b - packetContacts d - graphFlags d b

theorem collect (hs : support d b) (hd : determinantSum d b) (G : ℕ) :
    weighted E b.pr (fun p v => smallTerms d b p v G) = localTarget d b G := by
  unfold localTarget
  rw [← leafIdentity d b hs, ← prefixIdentity d b G, ← packetIdentity d b hs,
      ← (show weighted E b.pr (graphNu d b) = graphLog d b from hd)]
  unfold weighted smallTerms graphLeft graphFlags
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.mul_sum, mul_left_comm (Module.finrank ℚ E : ℝ)]

theorem lowerSmall (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G)
    (hs : support d b) (hd : determinantSum d b)
    (hc : combinedAt d b t U sys q) (h : smallChecks d b t U sys q) :
    smallLE (localTarget d b) (fixedSavings d b t U sys q) := by
  have hh := allSmall d b t U sys q hc h
  intro ε hε
  filter_upwards [hh ε hε] with G he
  rwa [← collect d b hs hd]

end
end Erdos366.Skeleton.Neutral
