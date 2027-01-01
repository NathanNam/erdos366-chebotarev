import SK211HJet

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


variable {v : FinPlace E} {κ : ℝ}

/-- Combining the primed rows after removing their exactly tapped
discrepancies, with no division even for a zero coefficient. -/
theorem row211 (Z : ScaledModel v κ) (I : Sector) (g : Gal(E/ℚ))
    {q N r s : ℕ} {u w H : ℝ}
    (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N) (hr : q+N-1 ≤ r) (hs : r < s)
    (hu : 0 < u) (hH : 0 ≤ H) (he : w*H ≤ Erdos366.Rho.top v.resPrime N r s)
    {A B : Type} [Fintype A] [Fintype B] {W : World Z.series}
    (X : A → W.Val (fun _ => 𝓞 E)) (Y : B → W.Val (fun _ => 𝓞 E))
    (m : A → 𝓞 E) (R : A → B → 𝓞 E)
    (hx : ∀ i, HasCell211 Z I g q r s u w H W (X i))
    (hR : ∀ i, W.HasTapMod (.full I) H 0 (fun j ω => X i j ω - ∑ k, R i k * Y k j ω)) :
    HasCell211 Z I g q r s u w H W (fun j ω => ∑ k, (∑ i, m i * R i k) * Y k j ω) := by
  let U : A → W.Val (fun _ => 𝓞 E) := fun i j ω => ∑ k, R i k * Y k j ω
  have hU (i : A) : HasCell211 Z I g q r s u w H W (U i) :=
    cellDiff211 (hx i) (cellExact211 Z I g q r s u w H hκ hu hH (hR i))
  have hC := cellSum211 (W := W) (fun i j ω => m i * U i j ω)
    (fun i => cellMul211 hκ hq hn hr hs hu hH he (hU i) (m i))
  refine World.Has.congr hC (.of_forall fun j => funext fun ω => ?_)
  apply congrArg (modO (v.resPrime.val^r))
  simp only [U,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

/-- Project the combined row to a target with the same coefficients
outside the tapped coordinates. The target may retain any block. -/
theorem project211 (Z : ScaledModel v κ) (I : Sector) (g : Gal(E/ℚ))
    {q N r s : ℕ} {u w H : ℝ}
    (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N) (hr : q+N-1 ≤ r) (hs : r < s)
    (hu : 0 < u) (hH : 0 ≤ H) (he : w*H ≤ Erdos366.Rho.top v.resPrime N r s)
    {A B : Type} [Fintype A] [Fintype B] {W : World Z.series}
    (X : A → W.Val (fun _ => 𝓞 E)) (Y : B → W.Val (fun _ => 𝓞 E))
    (m : A → 𝓞 E) (R : A → B → 𝓞 E) (T : B → 𝓞 E)
    (hx : ∀ i, HasCell211 Z I g q r s u w H W (X i))
    (hR : ∀ i, W.HasTapMod (.full I) H 0 (fun j ω => X i j ω - ∑ k, R i k * Y k j ω))
    (hy : ∀ k, (∑ i, m i * R i k) ≠ T k → W.HasTapMod (.full I) H 0 (Y k)) :
    HasCell211 Z I g q r s u w H W (fun j ω => ∑ k, T k * Y k j ω) := by
  have hF := row211 Z I g hκ hq hn hr hs hu hH he X Y m R hx hR
  let D (k : B) : 𝓞 E := (∑ i, m i * R i k) - T k
  have hd (k : B) : W.HasTapMod (.full I) H 0 (fun j ω => D k * Y k j ω) := by
    by_cases h : (∑ i, m i * R i k) = T k
    · simp only [D,h,sub_self,zero_mul]
      exact World.hasTapMod_zero
    · exact (hy k h).mul_left _
  have hD := cellSum211 (W := W) (fun k j ω => D k * Y k j ω)
    (fun k => cellExact211 Z I g q r s u w H hκ hu hH (hd k))
  refine World.Has.congr (cellSub211 hF hD) (.of_forall fun j => funext fun ω => ?_)
  simp only [D,sub_mul,Finset.sum_sub_distrib,sub_sub_cancel]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.row211
#print axioms Erdos366.Skeleton.Neutral.project211
