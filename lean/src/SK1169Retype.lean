import SK1162Tests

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


omit [IsGalois ℚ E] [NumberField E] in
/-- Changing the denominator preserves the sector of the signal. The
integrality witnesses are only required on the actual assignments. -/
theorem retype1169 {X : Type} {A : Env X} (w : WindowPrice.Win E A) (d : 𝓞 E)
    (h : ∀ a, IsIntegral ℤ ((d : E) * ((w.x a : E) / (w.d : E)))) :
    A.Typed w.cut.I (fun a => (⟨_,h a⟩ : 𝓞 E)) := by
  intro a b hab
  apply RingOfIntegers.ext
  exact w.typed.post (fun t : 𝓞 E => (d : E) * ((t : E) / (w.d : E))) hab


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.retype1169
