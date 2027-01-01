import SK877End
import SK874End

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


open Finset WindowPrice
open scoped BigOperators
set_option maxHeartbeats 5200000
set_option maxRecDepth 28000
variable (p : Plan d G) (i : ↥d.positiveMass) (l : L)
local notation "U₀" => fiber596 d p i l

local notation "β₀" => interval877 d p i l
local notation "g₀" => gal877 d p i l

omit [IsGalois ℚ E] in
theorem endpoints878 (j : ↥U₀) :
    endpoints837 p.κ₀ (β₀ j) = reciprocal d p j.val := by
  have h : j.val.1 = l := (mem_filter.mp j.property).2
  rw [reciprocal,h]
  rfl

omit [IsGalois ℚ E] in
theorem mass878 :
    mass843 β₀ p.κ₀ = ∑ z ∈ U₀, ((reciprocal d p z).2 - (reciprocal d p z).1) := by
  rw [← Finset.sum_coe_sort U₀,mass843]
  refine sum_congr rfl fun z _ => ?_
  rw [← endpoints878 d p i l z]
  rfl

theorem raw878 (φ : E →+* ℂ) : raw874 g₀ φ β₀ p.κ₀ = rawAt d p U₀ φ := by
  unfold raw874 rawAt
  refine congrArg₂ (fun a b : ℝ => (a-b/2)/2) ?_ ?_
  · rw [← Finset.sum_coe_sort U₀]
    exact sum_congr rfl fun j _ => congrArg rawOne (endpoints878 d p i l j)
  rw [← Finset.sum_coe_sort U₀]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_coe_sort U₀]
  refine sum_congr rfl fun k _ => ?_
  simp only [cross873,endpoints878,rev871,gal877,Subtype.ext_iff]

theorem fee878 (a : Fin p.A) (hne : (U₀).Nonempty) :
    let Y := Real.sqrt (1 + rmsCap d p a i l ^ 2)
    (p.tag l).mass * (batch G : ℝ) * ((𝔼 φ : E →+* ℂ, raw874 g₀ φ β₀ p.κ₀) +
      mass843 β₀ p.κ₀/2 * Real.log (Y^2 + jointConstant*(((U₀).card : ℝ)-1)*Y)) =
    currentCharge d p a i l := by
  intro Y
  rw [mass878,expect_eq_sum_div_card,card_univ,Embeddings.card]
  simp only [raw878]
  unfold currentCharge
  dsimp only
  unfold fiber596 at hne ⊢
  rw [ite_eq_left hne]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.endpoints878
#print axioms Erdos366.Skeleton.Neutral.mass878
#print axioms Erdos366.Skeleton.Neutral.raw878
#print axioms Erdos366.Skeleton.Neutral.fee878
