import SK1581End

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


open Erdos366.MixedGate WindowPrice Erdos366.TwoCuts Erdos366.FixedTaps
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
set_option maxHeartbeats 620000
set_option maxRecDepth 8600
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
  (P : Read Z.series (fun _ => A)) (B : Read Z.series (fun _ => A)) {c b : Family X} {e : ℝ}
variable {I : Type} [Fintype I] (T : I → Tap E A)
    (s t : I → ℝ) (ord : I ≃ Fin (Fintype.card I)) (u : I → ℝ)
omit [IsGalois ℚ E]

theorem raw1654 (hp : P.Realizes (fun i => b (Z.series.lab i)))
    (D : Read Z.series (fun _ => A)) :
    (actual Z A b).eval D (fun _ => id) = (P ⊔ D).cost - P.cost := by
  have hx := hp.eval_sup (Ctx.assigns_base Z.series (fun _ => A)) D
  simp only [Body.comap_id] at hx
  exact eq_sub_of_add_eq' hx.symm

theorem compare1654 (hp : P.Realizes (fun i => b (Z.series.lab i)))
    (hb : B.Realizes (fun i => c (Z.series.lab i)))
    (h : Covers Z A c b e) (D : Read Z.series (fun _ => A)) :
    |((P ⊔ D).cost - P.cost) - ((B ⊔ D).cost - B.cost)| ≤ Asymptotic.const Z.U e := by
  have cmp := chain_eval (h (Ctx.base Z.series (fun _ => A)) rfl
    (fun _ => holds_tap)) D (fun _ => id)
  rw [← raw1654 Z P hp D,← raw1654 Z B hb D]
  exact cmp

theorem attached1654 (hp : P.Realizes (fun i => b (Z.series.lab i)))
    (hb : B.Realizes (fun i => c (Z.series.lab i)))
    (h : Covers Z A c b e) (D : Test E A) (W : Read Z.series (fun _ => A))
    (hst : s ≤ t) (ha : Antitone (t ∘ ord.symm))
    (step : ∀ i : I, ∀ R : Read Z.series (fun _ => A),
      P ≤ R → W ≤ R → D.read Z ≤ R → (T i).read Z (s i) ≤ R →
      (∀ j, ord j < ord i → (T j).read Z (t i) ≤ R) →
      (R ⊔ (T i).read Z (t i)).cost - R.cost ≤ Asymptotic.const Z.U (u i)) :
    (B ⊔ (readings229 D T t).read Z).cost -
      ((B ⊔ (readings229 D T s).read Z) ⊔ W).cost ≤
        Asymptotic.const Z.U ((∑ i, u i) + (e+e)) := by
  let S := (readings229 D T s).read Z
  let F := (readings229 D T t).read Z
  have hw := walk1581 Z (P ⊔ W) D T s t ord u hst ha
    (fun i R hR => step i R (le_sup_left.trans hR) (le_sup_right.trans hR))
  have h₁ : (P ⊔ F).cost - (P ⊔ (S ⊔ W)).cost ≤ Asymptotic.const Z.U (∑ i, u i) := by
    rw [sup_comm S W,← sup_assoc]
    exact (sub_le_sub (Read.cost_mono (sup_le_sup le_sup_left le_rfl)) le_rfl).trans hw
  have hD := (abs_le.mp (compare1654 Z P B hp hb h (S ⊔ W))).2
  have hF := neg_le.mp (abs_le.mp (compare1654 Z P B hp hb h F)).1
  rw [map_add,map_add,sup_assoc]
  refine le_trans (le_of_eq ?_) (add_le_add h₁ (add_le_add hD hF))
  unfold S F
  abel

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raw1654
#print axioms Erdos366.Skeleton.Neutral.compare1654
#print axioms Erdos366.Skeleton.Neutral.attached1654
