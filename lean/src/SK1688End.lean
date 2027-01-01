import SK1667End
import SK1668End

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


open Finset
set_option maxHeartbeats 890000
set_option maxRecDepth 9600
variable {B C : Type} (F : Finset B) (P : Finset C)
    (o : B → ℕ) (D : B → Band) (W : C → Band) (β : ℝ) (m : ℕ) (h : C → Fin m → ℝ)

theorem savings1688 (hβ : 0 ≤ β) (hh : ∀ c ∈ P, ∀ a, 0 ≤ h c a)
    (ho : ∀ b ∈ F, o b ≤ m)
    (sep : ∀ i ∈ F.disjSum P, ∀ j ∈ F.disjSum P, i ≠ j →
      Disjoint ((Sum.elim D W i : Band) : Set ℝ) ((Sum.elim D W j : Band) : Set ℝ)) :
    (∑ b ∈ F, (o b:ℝ)*(D b).len)*β + (∑ c ∈ P, ∑ a : Fin m, (W c).len * h c a) ≤
      area1668 (F.disjSum (P ×ˢ (univ : Finset (Fin m))))
        (Sum.elim D (fun x => W x.1)) (Sum.elim o (fun x => x.2.val+1))
        (Sum.elim (fun _ => β) (fun x => h x.1 x.2)) m := by
  let Q := F.disjSum (P ×ˢ (univ : Finset (Fin m)))
  let L₁ : B ⊕ (C × Fin m) → Band := Sum.elim D (fun x => W x.1)
  let H : B ⊕ (C × Fin m) → ℝ := Sum.elim (fun _ => β) (fun x => h x.1 x.2)
  let O : B ⊕ (C × Fin m) → ℕ := Sum.elim o (fun x => x.2.val+1)
  let X (k : ℕ) := (F.filter (fun b => k < o b)).disjSum
    (P ×ˢ ((univ : Finset (Fin m)).filter (fun a => a.val = k)))
  have incl (k : ℕ) (_ : k < m) : X k ⊆ Q.filter fun i => k < O i := by
    rintro (b|⟨c,a⟩) hi
    · obtain ⟨hb,hb'⟩ := mem_filter.mp (inl_mem_disjSum.mp hi)
      exact mem_filter.mpr ⟨inl_mem_disjSum.mpr hb,hb'⟩
    · obtain ⟨hc,ha⟩ := mem_product.mp (inr_mem_disjSum.mp hi)
      have he : a.val = k := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨inr_mem_disjSum.mpr (mem_product.mpr ⟨hc,mem_univ _⟩),
        he.symm.trans_lt (Nat.lt_succ_self _)⟩
  have nn : ∀ i ∈ Q, 0 ≤ H i := by
    rintro (b|⟨c,a⟩) hi
    · exact hβ
    · exact hh c (mem_product.mp (inr_mem_disjSum.mp hi)).1 a
  have split : ∀ k < m, ∀ i ∈ X k, ∀ j ∈ X k, i ≠ j →
      Disjoint (L₁ i : Set ℝ) (L₁ j : Set ℝ) := by
    let π : B ⊕ (C × Fin m) → B ⊕ C := Sum.map id Prod.fst
    have valid (k : ℕ) : ∀ i ∈ X k, π i ∈ F.disjSum P := by
      rintro (b|⟨c,a⟩) hi
      · exact inl_mem_disjSum.mpr (mem_filter.mp (inl_mem_disjSum.mp hi)).1
      · exact inr_mem_disjSum.mpr (mem_product.mp (inr_mem_disjSum.mp hi)).1
    have band (i : B ⊕ (C × Fin m)) : L₁ i = Sum.elim D W (π i) := by cases i <;> rfl
    intro k _ i hi j hj hne
    rw [band i,band j]
    refine sep _ (valid k i hi) _ (valid k j hj) (fun he => hne ?_)
    rcases i with b|⟨c,a⟩ <;> rcases j with b'|⟨c',a'⟩
    · exact congrArg Sum.inl (Sum.inl.inj he)
    · cases he
    · cases he
    · have hc : c = c' := Sum.inr.inj he
      have ha : a.val = k := (mem_filter.mp (mem_product.mp (inr_mem_disjSum.mp hi)).2).2
      have hb : a'.val = k := (mem_filter.mp (mem_product.mp (inr_mem_disjSum.mp hj)).2).2
      rw [hc,Fin.ext (ha.trans hb.symm)]
  refine le_trans (le_of_eq ?_) (layers1667 Q L₁ H m O X incl nn split)
  simp only [X,sum_disjSum,sum_product,L₁,H,Sum.elim_inr,Sum.elim_inl]
  rw [sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [sum_filter,sum_mul]
    rw [sum_comm (s:=range m)]
    refine sum_congr rfl fun b hb => ?_
    have hbf : (range m).filter (fun k => k < o b) = range (o b) := by
      ext k
      rw [mem_filter,mem_range,mem_range]
      exact ⟨And.right,fun hk => ⟨hk.trans_le (ho b hb),hk⟩⟩
    rw [← sum_filter,hbf,sum_const,card_range,nsmul_eq_mul,mul_assoc]
  · rw [sum_comm (s:=range m)]
    refine sum_congr rfl fun c _ => ?_
    simp only [sum_filter]
    rw [sum_comm (s:=range m)]
    refine sum_congr rfl fun i _ => ?_
    simp [i.isLt]

theorem difference1688 {a : ℝ} (hβ : 0 ≤ β) (hh : ∀ c ∈ P, ∀ i, 0 ≤ h c i)
    (ho : ∀ b ∈ F, o b ≤ m)
    (sep : ∀ i ∈ F.disjSum P, ∀ j ∈ F.disjSum P, i ≠ j →
      Disjoint ((Sum.elim D W i : Band) : Set ℝ) ((Sum.elim D W j : Band) : Set ℝ)) :
    (∑ b ∈ F, (o b:ℝ)*(D b).len)*β + (∑ c ∈ P, ∑ i : Fin m, (W c).len * h c i) ≤
      area1668 (F.disjSum (P ×ˢ (univ : Finset (Fin m))))
        (Sum.elim D (fun x => W x.1)) (Sum.elim o (fun x => x.2.val+1))
        (fun i => Sum.elim (fun _ => a+β) (fun x => a+h x.1 x.2) i - a) m := by
  have he : (fun i : B ⊕ (C × Fin m) =>
      Sum.elim (fun _ => a+β) (fun x => a+h x.1 x.2) i - a) =
      Sum.elim (fun _ => β) (fun x => h x.1 x.2) := by
    funext i
    cases i <;> simp
  rw [he]
  exact savings1688 F P o D W β m h hβ hh ho sep

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.savings1688
#print axioms Erdos366.Skeleton.Neutral.difference1688
