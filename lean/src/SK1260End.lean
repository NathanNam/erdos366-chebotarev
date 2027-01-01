import SK1259End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (M : ScaledModel v κ) (ι₀ : F →+* M.B)

variable (U : ∀ i, Win K (signal1256 Q i))

theorem tiltBound1260 (κ δ : ℝ) (hδ : δ ∈ Set.Ioo (0:ℝ) 1)
    (θ : Option (InfinitePlace K)) (i : Ordinary1178 Q) :
    |tilt1257 Q (raise1259 Q κ δ θ) i| ≤ 1 + |bump1259 Q κ θ i| := by
  rw [classify1259]
  split
  · rw [abs_zero]
    positivity
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (abs_of_pos hδ.1).le.trans hδ.2.le

theorem exterior1260 (V : Finset (FinPlace K))
    (hs : ∀ i v, v ∉ V → (v : FinPlace K).abv ((U i).d:K) = 1) (a κ : ℝ) :
    ∀ᶠ off : ℝ in atBot, ∀ δ ∈ Set.Ioo (0:ℝ) 1, ∀ (θ : Option (InfinitePlace K))
      (v : FinPlace K) (k : ℝ), k = 0 ∨ k = κ →
      ∀ i : Ordinary1178 Q, off + 2*|(U i).slope v k + tilt1257 Q (raise1259 Q κ δ θ) i| /
        (band1178 Q i).lo ≤ a := by
  let r (i : Ordinary1178 Q) : Option (↥V) → ℝ
    | none => 0
    | some t => (U i).slope t.val κ
  have h : ∀ᶠ off : ℝ in atBot, ∀ θ i j,
      off ≤ a - 2*(|r i j|+(1+|bump1259 Q κ θ i|))/(band1178 Q i).lo :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_le_atBot _
  filter_upwards [h] with off ho δ hδ θ v k hk i
  have he : ∃ j, (U i).slope v k = r i j := by
    rcases hk with rfl | rfl
    · exact ⟨none,Win.slope_zero _⟩
    by_cases hv : v ∈ V
    · exact ⟨some ⟨v,hv⟩,rfl⟩
    exact ⟨none,by simp [r,Win.slope,hs i v hv]⟩
  obtain ⟨j,hj⟩ := he
  rw [hj]
  refine le_trans ?_ (le_sub_iff_add_le.mp (ho θ i j))
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add le_rfl (tiltBound1260 Q κ δ hδ θ i))) (by norm_num))
    (band1178 Q i).pos.le)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tiltBound1260
#print axioms Erdos366.Skeleton.Neutral.exterior1260
