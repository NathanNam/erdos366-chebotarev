import SK1567End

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


open Finset Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
set_option maxHeartbeats 1300000
set_option maxRecDepth 13000
omit [IsGalois ℚ E]

section
variable {m : ℕ} {T : Type}

def pad1693 [Zero T] (w : Fin m → T) (i : Fin (max 1 m)) : T :=
  if hi : i.val < m then w ⟨i.val,hi⟩ else 0

theorem inside1693 [Zero T] (w : Fin m → T) (i : Fin m) :
    pad1693 w (i.castLE (le_max_right 1 m)) = w i := by
  unfold pad1693
  rw [dite_eq_left (show (i.castLE (le_max_right 1 m)).val < m from i.isLt)]
  rfl

theorem outside1693 [Zero T] (w : Fin m → T) (i : Fin (max 1 m)) (hi : m ≤ i.val) :
    pad1693 w i = 0 := by
  exact dite_eq_right (not_lt.mpr hi)

theorem sumPad1693 [AddCommMonoid T] (w : Fin m → T) :
    (∑ i, pad1693 w i) = ∑ i, w i := by
  symm
  refine Fintype.sum_of_injective _ (Fin.castLE_injective (le_max_right 1 m)) _ _ ?_ ?_
  · intro i hi
    exact outside1693 w i (le_of_not_gt fun hn => hi ⟨⟨i.val, hn⟩, rfl⟩)
  · exact fun i => (inside1693 w i).symm

theorem family1693 {C : Type} (F : Finset C) (w : C → Fin m → ℝ) (b : C → ℝ) :
    (∑ c ∈ F, ∑ i, b c * pad1693 (w c) i) = ∑ c ∈ F, ∑ i, b c * w c i := by
  exact sum_congr rfl fun c _ => by rw [← mul_sum,← mul_sum,sumPad1693]
end

variable {A : Type} [Fintype A] (M : Rows d) (H : ℝ) (h : Fin (Count d) → ℝ)
    (f : Gal(E/ℚ) → Fin d.mesh.N → Fin (Fintype.card L) → A → ℝ)

theorem count1693 (g : Gal(E/ℚ)) (m : Fin d.mesh.N) :
    (∑ a : Fin (Fintype.card L),
      ∑ j ∈ pivots (jetSubspace d M 1 g (middle1567 d m) (a.val+1)), (H - h j)) =
      ∑ j, (H - h j) * (order1566 d M j g (middle1567 d m) : ℝ) := by
  let R (a : Fin (Fintype.card L)) := pivots (jetSubspace d M 1 g (middle1567 d m) (a.val+1))
  calc
    _ = ∑ a : Fin (Fintype.card L), ∑ j, if j ∈ R a then H - h j else 0 := by
      exact sum_congr rfl fun a _ => (sum_ite_mem_eq (R a) (fun j => H - h j)).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl

theorem total1693 (D : ℝ) (hf : ∀ g m a, (∑ z, f g m a z) =
    (∑ j ∈ pivots (jetSubspace d M 1 g (middle1567 d m) (a.val+1)), (H - h j))/2) :
    (∑ z, ∑ g, ∑ m, ∑ a, (piece1567 d m).len * (f g m a z / D)) =
      (∑ j, (H-h j)*deduction d M j)/2/D := by
  have localEq (g : Gal(E/ℚ)) (m : Fin d.mesh.N) :
      (∑ z, ∑ a, (piece1567 d m).len * (f g m a z / D)) =
      (∑ j, (H-h j)*((order1566 d M j g (middle1567 d m):ℝ)*(piece1567 d m).len))/2/D := by
    rw [sum_comm]
    simp only [← mul_sum,← sum_div,hf,count1693]
    rw [← mul_div_assoc,← mul_div_assoc,mul_sum]
    exact congrArg (fun x : ℝ => x/2/D) (sum_congr rfl fun j _ => by ring)
  have per (j : Fin (Count d)) : (H-h j)*deduction d M j =
      ∑ g : Gal(E/ℚ), ∑ m : Fin d.mesh.N,
        (H-h j)*((order1566 d M j g (middle1567 d m):ℝ)*(piece1567 d m).len) := by
    rw [priced1566]
    simp only [mul_sum]
    rfl
  simp_rw [per]
  conv_rhs => rw [sum_comm,sum_div,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  conv_rhs => rw [sum_comm,sum_div,sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => localEq g m

theorem padded1693 (D : ℝ) (hf : ∀ g m a, (∑ z, f g m a z) =
    (∑ j ∈ pivots (jetSubspace d M 1 g (middle1567 d m) (a.val+1)), (H - h j))/2) :
    (∑ z, ∑ g, ∑ m, ∑ a, (piece1567 d m).len * pad1693 (fun i => f g m i z / D) a) =
      (∑ j, (H-h j)*deduction d M j)/2/D := by
  refine Eq.trans ?_ (total1693 d M H h f D hf)
  refine sum_congr rfl fun z _ => sum_congr rfl fun g _ => ?_
  exact family1693 univ (fun m i => f g m i z / D) (fun m => (piece1567 d m).len)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pad1693
#print axioms Erdos366.Skeleton.Neutral.inside1693
#print axioms Erdos366.Skeleton.Neutral.outside1693
#print axioms Erdos366.Skeleton.Neutral.sumPad1693
#print axioms Erdos366.Skeleton.Neutral.family1693
#print axioms Erdos366.Skeleton.Neutral.count1693
#print axioms Erdos366.Skeleton.Neutral.total1693
#print axioms Erdos366.Skeleton.Neutral.padded1693
