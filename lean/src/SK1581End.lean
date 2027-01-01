import SK1581Price
import SK1581Walk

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


open WindowPrice Erdos366.TwoCuts Erdos366.FixedTaps
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
set_option maxHeartbeats 620000
set_option maxRecDepth 8600
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
  (P : Read Z.series (fun _ => A)) (B : Test E A) {c b : Family X} {e : ℝ}
variable {I : Type} [Fintype I] (T : I → Tap E A)
    (s t : I → ℝ) (ord : I ≃ Fin (Fintype.card I)) (u : I → ℝ)

omit [IsGalois ℚ E] in
theorem allAtOnce1581 (sys : WindowPrice.System E) (v : FinPlace E)
    (D : Test E A) (ht : (B + D).Pure) (hst : s ≤ t) (ha : Antitone (t ∘ ord.symm))
    (h : ∀ κ : ℝ, 0 < κ → ∀ Z : ScaledModel v κ,
      ∃ (P : Read Z.series (fun _ => A)) (c b : Family X),
        P.Realizes (fun i => b (Z.series.lab i)) ∧
        (B.read Z).Realizes (fun i => c (Z.series.lab i)) ∧
        Covers Z A c b e ∧
        ∀ i : I, ∀ R : Read Z.series (fun _ => A),
          P ≤ R → D.read Z ≤ R → (T i).read Z (s i) ≤ R →
          (∀ j, ord j < ord i → (T j).read Z (t i) ≤ R) →
          (R ⊔ (T i).read Z (t i)).cost - R.cost ≤ Asymptotic.const Z.U (u i)) :
    sys.C.cost (readings229 (B + D) T t) - sys.C.cost (readings229 (B + D) T s) ≤
      (∑ i, u i) + (e+e) := by
  apply coldDiff229 sys v _ _ (pureReadings229 _ T ht _) (pureReadings229 _ T ht _)
  intro κ hk Z
  obtain ⟨P,c,b,hp,hb,hc,step⟩ := h κ hk Z
  have hd := walk1581 Z P D T s t ord u hst ha step
  have hm := ends1581 Z P B hp hb hc _ _ hd
  simpa only [readings229,add_assoc] using hm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.allAtOnce1581
