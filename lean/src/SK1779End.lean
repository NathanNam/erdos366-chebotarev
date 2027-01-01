import SK1711End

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


open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice Erdos366.TwoCuts
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open scoped NumberField
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {A : Env X} {B : Env Y} {g : Y → X} {R : Test E A} {U : Test E A}
  {b : Family X} {e a : ℝ} {v₀ : FinPlace E} {κ : ℝ}
omit [IsGalois ℚ E]

theorem extra1779 (h : extends1503 R b e) (loc : B.Local A g)
    (Z : ScaledModel v₀ κ) (P : Read Z.series (fun _ => A))
    (hp : P.Realizes (fun i => b (Z.series.lab i)))
    (hu : (U.read Z).UB P (Asymptotic.const Z.U a))
    (F : Read Z.series (fun _ => B)) (hf : ((R.pull loc).read Z) ≤ F) :
    (F ⊔ (U.pull loc).read Z).cost ≤ F.cost + Asymptotic.const Z.U (e+e+a) := by
  have empty : Covers Z B (fun _ => 0) (fun _ => 0) 0 := by
    intro Γ _ _
    rw [map_zero]
    exact .start
  obtain ⟨w,hw,cmp⟩ := h.2 loc Z empty
  simp only [zero_add] at cmp
  let p : Read Z.series (fun _ => B) := P.comap (fun _ => g)
  have lifted : p.Realizes (fun i => (b (Z.series.lab i)).comap g) :=
    hp.comap (.of_forall fun _ => loc)
  have one := debit1711 (A:=B) (c:=w) (b:=fun i => (b i).comap g) (e:=e)
    Z p ((R.pull loc).read Z) F p lifted hw cmp hf le_sup_left
  have u : ((U.pull loc).read Z).UB p (Asymptotic.const Z.U a) := by
    rw [Test.read_pull]
    exact Read.UB.comap (.of_forall fun _ => loc) hu
  refine (u.sup_left F).cost.trans ?_
  rw [map_add (Asymptotic.const Z.U) (e+e) a, ← add_assoc]
  exact add_le_add one le_rfl

theorem price1779 {Q : TestPrice E} (hQ : Q.At v₀ κ)
    (h : extends1503 R b e) (loc : B.Local A g)
    (extra : ∀ Z : ScaledModel v₀ κ, ∃ P : Read Z.series (fun _ => A),
      P.Realizes (fun i => b (Z.series.lab i)) ∧ (U.read Z).UB P (Asymptotic.const Z.U a))
    (T : Test E B) (ht : ∀ Z : ScaledModel v₀ κ, ((R.pull loc).read Z) ≤ T.read Z) :
    Q.cost (T + U.pull loc) ≤ Q.cost T + (e+e+a) := by
  apply hQ.le (.cost _) ((TestPrice.Aff.cost T).add (.const _))
  intro Z
  rw [← Asymptotic.const_le (u:=Z.U),map_add,ScaledModel.const_testPrice,
    ScaledModel.const_testPrice,Test.read_add]
  obtain ⟨P,hp,hu⟩ := extra Z
  exact extra1779 h loc Z P hp hu _ (ht Z)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extra1779
#print axioms Erdos366.Skeleton.Neutral.price1779
