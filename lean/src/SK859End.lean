import SK844End
import SK855End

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


open Finset Erdos366.Register Erdos366.Noise
variable {C D X : Type} [Fintype D] [Fintype C] [DecidableEq C]
    (I : D → Band) (κ : ℝ) (u : D → C) (N : D → Prop)
local notation "F[" i "]" => {j : D // u j = i}
set_option maxHeartbeats 4500000
set_option maxRecDepth 28000

def fiberFee859 := ∑ i : C, fee843 (fun j : F[i] => I j.val) (fun j => N j.val) κ

theorem split859 (f : D → ℝ) : (∑ i : C, ∑ t : F[i], f t.val) = ∑ j, f j := by
  have e := (Equiv.sigmaFiberEquiv u).sum_comp f
  rw [Fintype.sum_sigma] at e
  exact e

theorem mass859 : (∑ i : C, mass843 (fun j : F[i] => I j.val) κ) = mass843 I κ :=
  split859 u (fun j => κ / (I j).lo - κ / (I j).hi)

def moment859 [Fintype X] (w : X → D → ℂ) :=
  ∑ j, (κ / (I j).lo - κ / (I j).hi) * rmean (fun x => ‖w x j‖^2)

theorem weighted859 [Fintype X] (w : X → D → ℂ) (f : C → X → ℂ)
    (hf : ∀ x j, w x j = if N j then star (f (u j) x) else f (u j) x) :
    (∑ i : C, mass843 (fun j : F[i] => I j.val) κ *
      rmean (fun x => ‖f i x - 0‖^2)) = moment859 I κ w := by
  unfold moment859
  rw [← split859 u]
  refine sum_congr rfl fun i _ => ?_
  rw [mass843,sum_mul]
  refine sum_congr rfl fun j _ => congrArg ((κ / (I j.val).lo - κ / (I j.val).hi) * ·) ?_
  apply congrArg rmean
  funext x
  rw [hf,j.property,sub_zero]
  split <;> simp

theorem indexed859 {k : C → ℕ} (hk : ∀ i, Fintype.card (F[i]) = k i + 1)
    (hκ : 0 < κ)
    (ho : ∀ i j, i ≠ j → u i = u j → (N i ↔ N j) →
      (I i).hi ≤ (I j).lo ∨ (I j).hi ≤ (I i).lo) :
    ∃ (σ : (Σ i, Fin (k i+1)) ≃ D) (s : ∀ i, Spacing.Data (k i+1)),
      (∀ i t, (s i).p t = κ / (I (σ ⟨i,t⟩)).lo) ∧
      (∀ i t, (s i).q t = κ / (I (σ ⟨i,t⟩)).hi) ∧
      (∀ i t, u (σ ⟨i,t⟩) = i) ∧
      (∀ i t z, (s i).x z t = if N (σ ⟨i,t⟩) then star z else z) ∧
      (∀ i, (s i).r = mass843 (fun j : F[i] => I j.val) κ) ∧
      (∑ i, interaction802 (s i)) = fiberFee859 I κ u N := by
  choose s e hp hq hn using fun i => lists843 (fun j : F[i] => I j.val)
    (fun j => N j.val) κ hκ (hk i) (fun j t hj =>
      ho j.val t.val (fun h => hj (Subtype.ext h)) (j.property.trans t.property.symm))
  let σ := (Equiv.sigmaCongrRight (fun i => (e i).symm)).trans (Equiv.sigmaFiberEquiv u)
  have he (i : C) := exact843 (fun j : F[i] => I j.val)
    (fun j => N j.val) κ (s i) (e i) (hp i) (hq i) (hn i)
  refine ⟨σ,s,?_,?_,fun i t => ((e i).symm t).property,?_,fun i => (he i).1,
    sum_congr rfl fun i _ => (he i).2⟩
  · intro i t
    exact (congrArg (s i).p ((e i).apply_symm_apply t)).symm.trans (hp i ((e i).symm t))
  · intro i t
    exact (congrArg (s i).q ((e i).apply_symm_apply t)).symm.trans (hq i ((e i).symm t))
  intro i t z
  have h : (s i).b t < 0 ↔ N (σ ⟨i,t⟩) := by
    have h' := hn i ((e i).symm t)
    rw [Equiv.apply_symm_apply] at h'
    exact h'
  simp only [Spacing.Data.x,h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fiberFee859
#print axioms Erdos366.Skeleton.Neutral.split859
#print axioms Erdos366.Skeleton.Neutral.mass859
#print axioms Erdos366.Skeleton.Neutral.moment859
#print axioms Erdos366.Skeleton.Neutral.weighted859
#print axioms Erdos366.Skeleton.Neutral.indexed859
