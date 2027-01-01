import SK266End
import SK1514End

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


open Erdos366.RingGate Erdos366.BatchGate Erdos366.AgreeGate Erdos366.MomentProof
open scoped NumberField
open Module
omit [IsGalois ℚ E]

theorem batchSize1533 (s : Finset (FinPlace E)) {H p b : ℕ}
    (hb : 0 < b) (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ)
    (hH : 0 < H) (cover : Covers s H) (hp : p.Prime) (over : AboveAll s p)
    (split : Erdos366.BatchGate.Split E p) (r : ℕ) :
    Real.log (Nat.card (Batch (localData (actual s hb δ h)) (Erdos366.BatchGate.lengths s H p b r))) =
      (b:ℝ) * finrank ℚ E * Erdos366.BatchGate.width H p b r := by
  rw [digit_card s hb δ h hH cover hp over split r, log_total E hH hp.pos hb,
    RingOfIntegers.rank]

theorem sourceSize1533 {S₀ : Finset ℕ} (hs : PrimeSet S₀) {p b : ℕ}
    (hp : p.Prime) (out : p ∉ S₀) (split : Erdos366.BatchGate.Split E p)
    (hb : 0 < b) (δ : 𝓞 E) (h : ∀ v ∈ Erdos366.BatchGate.Places E (insert p S₀), OneStep v δ)
    (d₀ x₀ y₀ i r : ℕ) :
    let s := Erdos366.BatchGate.Places E (insert p S₀)
    let H := sourceH S₀ p d₀ x₀ y₀ i
    Real.log (Nat.card (Batch (localData (actual s hb δ h)) (Erdos366.BatchGate.lengths s H p b r))) =
      (b:ℝ) * finrank ℚ E * Erdos366.BatchGate.width H p b r := by
  intro s H
  have over : AboveAll s p := by
    intro v hv
    apply (mem_places _ v).mpr
    rw [hv]
    exact Finset.mem_insert_self _ _
  have support : Supported (baseProduct S₀) p H := by
    obtain ⟨U,hu,he⟩ := source_width hs hp.pos x₀ y₀ i d₀
    change U^d₀ = H at he
    rw [← he]
    exact supported_pow hu d₀
  exact batchSize1533 s hb δ h support.1 (support_cover E hs hp out support) hp over split r

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.batchSize1533
#print axioms Erdos366.Skeleton.Neutral.sourceSize1533
