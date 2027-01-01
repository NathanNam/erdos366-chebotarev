import M4Lift

namespace Erdos366.Prices.Mixing
open Erdos366.Prices.Body Erdos366.Prices.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K A B D : Type} [Field K] {v : AbsoluteValue K ℝ}

/-- A basis leg at a, or any local record with the same labels on support. -/
def HasTap (C : Cuts A) (F : D → A → K) : Prop :=
  ∃ (a : Plane) (f : A → D), C.full.At a f ∧ ∀ x i, F x i ≠ 0 → f i = x

variable [Fintype D]

def total (F : D → A → K) (i : A) : K := ∑ x, F x i

/-- The double sum in the paper with one extra basis index. -/
def tapped (F : D → A → K) (G : D → B → K) (h : D → D → D)
    (i : (A × B) × D) : K :=
  ∑ x, ∑ y, F x i.1.1 * G y i.1.2 * (if i.2 = h x y then 1 else 0)

theorem tapped_eq {F : D → A → K} {G : D → B → K} {f : A → D} {g : B → D}
    (hf : ∀ x i, F x i ≠ 0 → f i = x) (hg : ∀ y j, G y j ≠ 0 → g j = y)
    (h : D → D → D) :
    tapped F G h = record (tmul (total F) (total G)) (fun z => h (f z.1) (g z.2)) := by
  funext i
  unfold tapped
  rw [record,tmul_apply]
  rw [show (if i.2 = h (f i.1.1) (g i.1.2) then total F i.1.1 * total G i.1.2 else 0) =
    total F i.1.1 * total G i.1.2 * (if i.2 = h (f i.1.1) (g i.1.2) then 1 else 0) by
    split <;> simp]
  unfold total
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  by_cases hx : F x i.1.1 = 0
  · simp [hx]
  by_cases hy : G y i.1.2 = 0
  · simp [hy]
  rw [hf _ _ hx, hg _ _ hy]

def tapPrice (P : Functional circleWidth v) (C : Cuts A) (E : Cuts B)
    (F : D → A → K) (G : D → B → K) (b : Plane) (h : D → D → D) : WithBot ℝ :=
  ordinary P ((C.prod E).prod (finiteCut (Layout.atom b D))) (tapped F G h)

theorem tapPrice_eq (P : Functional circleWidth v) (C : Cuts A) (E : Cuts B)
    {F : D → A → K} {G : D → B → K} {f : A → D} {g : B → D}
    (hf : ∀ x i, F x i ≠ 0 → f i = x) (hg : ∀ y j, G y j ≠ 0 → g j = y)
    (b : Plane) (h : D → D → D) :
    tapPrice P C E F G b h =
      tapValue P (C.prod E) (tmul (total F) (total G)) (fun z => h (f z.1) (g z.2)) b := by
  rw [tapPrice, tapped_eq hf hg]
  rfl

end
end Erdos366.Prices.Mixing
