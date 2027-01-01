import SK229Update
import SK229Tel
import SK229Cold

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
open scoped BigOperators
variable {I X : Type} [Fintype I] [Finite X] [Nonempty X] {A : Env X}
  (P : Test E A) (T : I → Tap E A)

omit [IsGalois ℚ E] in
/-- The premise only concerns one new coordinate over its actual
starting context. Its assumptions include the reads of the earlier
coordinates at the new height. -/
theorem walk229 (sys : WindowPrice.System E) (v : FinPlace E) (hp : P.Pure)
    (s t : I → ℝ) (hst : s ≤ t) (ord : I ≃ Fin (Fintype.card I))
    (ha : Antitone (t ∘ ord.symm)) (b : I → ℝ)
    (h : ∀ i : I, ∀ κ : ℝ, 0 < κ → ∀ Z : ScaledModel v κ,
      let R := (readings229 P T (state229 ord s t (ord i).val)).read Z
      (T i).read Z (s i) ≤ R →
      (∀ j, ord j < ord i → (T j).read Z (t i) ≤ R) →
      (R ⊔ (T i).read Z (t i)).cost - R.cost ≤ Asymptotic.const Z.U (b i)) :
    sys.C.cost (readings229 P T t) - sys.C.cost (readings229 P T s) ≤ ∑ i, b i := by
  refine telescope229 ord s t (fun x => sys.C.cost (readings229 P T x)) b ?_
  intro i x
  have hi : x i = s i := by simp [x,state229]
  refine coldDiff229 sys v _ _ (pureReadings229 P T hp _) (pureReadings229 P T hp _) _ ?_
  intro κ hk Z
  rw [update229 P T x i _ (hi.le.trans (hst i))]
  refine h i κ hk Z ?_ ?_
  · exact (Tap.read_mono Z (T i) hi.ge).trans (present229 P T x i Z)
  · intro j hj
    exact (Tap.read_mono Z (T j) (ready229 ord s t ha i j hj)).trans (present229 P T x j Z)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.walk229
