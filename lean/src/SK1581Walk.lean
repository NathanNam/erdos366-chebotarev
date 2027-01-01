import SK229Walk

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
theorem walk1581 (hst : s ≤ t) (ha : Antitone (t ∘ ord.symm))
    (h : ∀ i : I, ∀ R : Read Z.series (fun _ => A),
      P ≤ R → B.read Z ≤ R → (T i).read Z (s i) ≤ R →
      (∀ j, ord j < ord i → (T j).read Z (t i) ≤ R) →
      (R ⊔ (T i).read Z (t i)).cost - R.cost ≤ Asymptotic.const Z.U (u i)) :
    (P ⊔ (readings229 B T t).read Z).cost - (P ⊔ (readings229 B T s).read Z).cost ≤
      Asymptotic.const Z.U (∑ i, u i) := by
  let F := fun x => (P ⊔ (readings229 B T x).read Z).cost
  let f := fun k => F (state229 ord s t k)
  calc
    _ = f (Fintype.card I) - f 0 := by
      unfold f
      rw [first229,last229]
    _ = ∑ i : Fin (Fintype.card I), (f (i.val+1) - f i.val) := by
      rw [← Finset.sum_range_sub f,← Fin.sum_univ_eq_sum_range]
    _ ≤ _ := by
      rw [← Equiv.sum_comp ord,map_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      let x := state229 ord s t (ord i).val
      have hi : x i = s i := by simp [x,state229]
      unfold f F
      rw [change229,update229 B T x i _ (hi.le.trans (hst i)),← sup_assoc]
      refine h i _ le_sup_left ?_ ?_ ?_
      · refine le_trans ?_ le_sup_right
        rw [readings229,Test.read_add]
        exact le_sup_left
      · exact ((Tap.read_mono Z (T i) hi.ge).trans (present229 B T x i Z)).trans le_sup_right
      · exact fun j hj => ((Tap.read_mono Z (T j) (ready229 ord s t ha i j hj)).trans
          (present229 B T x j Z)).trans le_sup_right

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.walk1581
