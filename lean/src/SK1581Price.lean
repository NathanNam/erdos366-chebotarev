import SK1537Tap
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


open Erdos366.MixedGate WindowPrice Erdos366.TwoCuts Erdos366.FixedTaps
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
set_option maxHeartbeats 620000
set_option maxRecDepth 8600
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
  (P : Read Z.series (fun _ => A)) (B : Test E A) {c b : Family X} {e : ℝ}

omit [IsGalois ℚ E] in
theorem bodyCost1581 (hp : P.Realizes (fun i => b (Z.series.lab i)))
    (D : Test E A) :
    (actual Z A b).eval (D.read Z) (fun _ => id) =
      (P ⊔ D.read Z).cost - P.cost := by
  have h := hp.eval_sup (Ctx.assigns_base Z.series (fun _ => A)) (D.read Z)
  simp only [Body.comap_id] at h
  exact eq_sub_of_add_eq' h.symm

omit [IsGalois ℚ E] in
theorem transfer1581 (hp : P.Realizes (fun i => b (Z.series.lab i)))
    (hb : (B.read Z).Realizes (fun i => c (Z.series.lab i)))
    (h : Covers Z A c b e) (D : Test E A) :
    |((P ⊔ D.read Z).cost - P.cost) - (((B+D).read Z).cost - (B.read Z).cost)| ≤
      Asymptotic.const Z.U e := by
  have cmp := chain_eval (h (Ctx.base Z.series (fun _ => A)) rfl
    (fun _ => holds_tap)) (D.read Z) (fun _ => id)
  rw [body_background hb] at cmp
  rw [← bodyCost1581 Z P hp D]
  exact cmp

omit [IsGalois ℚ E] in
theorem ends1581 (hp : P.Realizes (fun i => b (Z.series.lab i)))
    (hb : (B.read Z).Realizes (fun i => c (Z.series.lab i)))
    (h : Covers Z A c b e) (D F : Test E A) {u : ℝ}
    (h₁ : (P ⊔ F.read Z).cost - (P ⊔ D.read Z).cost ≤ Asymptotic.const Z.U u) :
    ((B+F).read Z).cost - ((B+D).read Z).cost ≤ Asymptotic.const Z.U (u + (e+e)) := by
  have hD := (abs_le.mp (transfer1581 Z P B hp hb h D)).2
  have hF := neg_le.mp (abs_le.mp (transfer1581 Z P B hp hb h F)).1
  rw [map_add,map_add]
  refine le_trans (le_of_eq ?_) (add_le_add h₁ (add_le_add hD hF))
  abel

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bodyCost1581
#print axioms Erdos366.Skeleton.Neutral.transfer1581
#print axioms Erdos366.Skeleton.Neutral.ends1581
