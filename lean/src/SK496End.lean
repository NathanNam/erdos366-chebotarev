import SK181AuxSolo
import SK390End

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
variable {K X I : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
    [Fintype I] (B : Test K A) (W : I → Win K A) (β : I → Band) (H : I → ℝ)

theorem match496 (ht : B.Taps) (hl : B.Literal) :
    ∃ t : TapList X, (Mux.solo t W β H).Match181
      (B + ∑ i, Test.win (W i) (β i) (H i)) := by
  obtain ⟨D, _, P, hP⟩ := Mux.exists_match181 B hl
  let _ : IsEmpty D := ⟨hP.win (fun _ => False) ht⟩
  have hf : B.fee181 = 0 := by rw [← hP.fee]; simp
  refine ⟨P.tap (), ?_, ?_, ?_⟩
  · intro p hp
    simpa [Mux.solo] using ((Test.all_add ..).mp hp).2
  · simp [Mux.solo, hf]
  · intro v κ L g δ
    rw [map_add, map_add, Test.read_add, hP.read]
    simp [Mux.solo, Mux.windows181]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.match496
