import A13Arch
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.Transcendence.Arith.Place.Value

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A K I X Y : Type} [Field K] [NumberField K] [Field A]
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {s : Finset (FinPlace K)}

/-- Each test may have a different finite index type and different placement. -/
structure Test (F : Type) [Field F] where
  index : Type
  fin : Finite index
  sites : Layout Plane index
  entries : index → F
  nz : entries ≠ 0
  integral : ∀ j, IsIntegral ℤ (entries j)

attribute [instance] Test.fin

abbrev Bundle (H : ColdPrice A) (i : K →+* A) (t : ℝ) (s : Finset (FinPlace K)) :=
  ∀ w : s, H.Sample i t w.val

def loss (T : Test K) {w : FinPlace K} (q : H.Sample i t w) : ℝ :=
  H.real T.sites (i ∘ T.entries) - q.price.real T.sites (i ∘ T.entries)

def cost (T : Test K) (P : Bundle H i t s) : ℝ :=
  ∑ w : s, w.val.place.weight * loss T (P w)

def excess (T : Test K) (P : Bundle H i t s) : ℝ := cost T P - t * Price.arch T.entries

omit [NumberField K] in
theorem Test.map_ne (T : Test K) (i : K →+* A) : i ∘ T.entries ≠ 0 := by
  intro h
  exact T.nz (funext fun x => i.injective ((congrFun h x).trans (map_zero i).symm))

theorem loss_nn (T : Test K) {w : FinPlace K} (q : H.Sample i t w) :
    0 ≤ loss T q := by
  apply sub_nonneg.mpr
  have hu : ∀ x, q.av ((i ∘ T.entries) x) ≤ 1 := fun x =>
    abv_le_one_of_isIntegral q.price.ultra
      ((T.integral x).map (i.toIntAlgHom))
  have h := q.upper T.sites hu
  rw [q.price.val_eq_real _ (T.map_ne i),H.val_eq_real _ (T.map_ne i)] at h
  exact WithBot.coe_le_coe.mp h

theorem cost_nn (T : Test K) (P : Bundle H i t s) : 0 ≤ cost T P :=
  Finset.sum_nonneg (fun w _ => mul_nonneg w.val.place.weight_pos.le (loss_nn T (P w)))

theorem one_test (hf : H.ProductFormulaAt i) (ht : 0 < t) (s : Finset (FinPlace K))
    (T : Test K) : ∃ P : Bundle H i t s, excess T P ≤ 0 := by
  obtain ⟨P,h⟩ := hf T.sites T.nz T.integral s ht
  refine ⟨P, ?_⟩
  have hn : -cost T P =
      ∑ w : s, w.val.place.weight *
        ((P w).price.real T.sites (i ∘ T.entries) - H.real T.sites (i ∘ T.entries)) := by
    simp only [cost,loss,← Finset.sum_neg_distrib,← mul_neg,neg_sub]
  rw [← hn] at h
  unfold excess
  linarith

end
end Erdos366.Prices.Laws
