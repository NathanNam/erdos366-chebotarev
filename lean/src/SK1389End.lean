import SK1388End
import SK1165End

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


open Finset WindowPrice Profile Gauss ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 9600000
set_option maxRecDepth 78000
variable {K : Type} [Field K] [NumberField K] {φ : InfinitePlace K → (K →+* ℂ)}
    (T : Test1162 K) (Q : Modes1162 T φ)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)

/-- Retain the pointwise floor actually proved before the eventual quantifier of 5.4.
This permits the floor to depend on the dilation. -/
theorem pointwise1389 :
  ∀ (_ : IsGalois ℚ K) (_ : IsTotallyComplex K)
    (D : Set ℝ), D.Countable → Dense D →
  ∀ (κ : ℝ) (hk : 0 < κ) (V : Finset (FinPlace K)) (b : ℕ)
    (A : Fin b → Test1162 K), (∀ u, allowed1162 D (A u)) →
    (∀ u i x v, 1 < (v : FinPlace K).abv (arg1162 (A u) i x) → v ∈ V) →
  ∀ (σ : InfinitePlace K → (K →+* ℂ)), (∀ v, InfinitePlace.mk (σ v) = v) →
  ∀ (Q : Partition1162 A σ), ∀ a : ℝ,
    let C := fun u => value1162 (Z₀.coldLab v₀) (A u) a 0
    let W := fun (v : FinPlace K) u => Z₀.mean v κ (fun z =>
      value1162 (Z₀.thermalLab hk z) (A u) a 0)
    let C' := fun (v : InfinitePlace K) u => value1162 (Z₀.coldLab v₀) (A u) a
      (fun i => match Q.r u i with
        | some B => κ * B v
        | none => 0)
    (∑ u, ∑ v ∈ V, v.place.weight * (C u - W v u)) ≤
      ∑ v, (Place.inf v).weight * ((∑ u, (C' v u - C u)) + κ * arch1162 A Q v) := by
  intro hG hT D hD hd κ hk V n A hA hx φ hφ Q a
  rcases split1284 Q with hn | ⟨h₁,h₂⟩
  · obtain ⟨U,hu,hu',hs,_,hm⟩ := clearing1259 Q V hx
    choose pp hp using fun i => choose1190 (A i) a
    let P₁ := insert v₀.resPrime (V.image fun v => v.resPrime)
    have hv₀ : v₀.resPrime ∈ P₁ := mem_insert_self ..
    have hp₁ : Nonempty P₁ := ⟨⟨_,hv₀⟩⟩
    have hv : ∀ v ∈ V, v.resPrime ∈ P₁ :=
      fun v h => mem_insert_of_mem (mem_image_of_mem _ h)
    have h := noGap1387 Q pp P₁ U hn D₀ Z₀ v₀ κ V hu hu' hs (fun i hi => (hm i hi).1)
      hp hk hv₀ hv hφ
    unfold gap1382 at h
    rw [sub_nonpos] at h
    have h0 : tilt1263 Q κ 0 none = 0 := by
      funext i j
      unfold tilt1263 raise1259
      cases Q.r i j <;> simp
    have hz (v : InfinitePlace K) (u : Fin n) : raise1259 Q κ 0 (some v) u =
        fun j => match Q.r u j with
        | some B => κ * B v
        | none => 0 := by
      funext j
      unfold raise1259
      cases Q.r u j <;> simp
    have he : raise1259 Q κ 0 none = 0 := h0
    simp only [marked1372,moved1378,h0,hz,he,Pi.zero_apply,mul_sum] at h
    rw [sum_comm] at h
    exact h
  · have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
    exact (empty1284 Z₀ v₀ hk Q (valid196 (core196 D₀ _ _)) V a).le


example : spectral54 Z₀ v₀ := by
  intro hG hT D hD hd κ hk V n A hA hx φ hφ Q
  exact .of_forall (pointwise1389 D₀ Z₀ v₀ hG hT D hD hd κ hk V n A hA hx φ hφ Q)

def single1389 (g : Factor) :
    Partition1162 (fun _ : Fin 1 => scaled1165 T g 0) φ where
  k := 0
  c := Fin.elim0
  disjoint := by rintro ⟨i,_⟩; exact Fin.elim0 i
  r := fun _ => Q.r
  unchanged := fun i => Fin.elim0 i
  legal := fun _ i => by
    have h := Q.legal i
    cases he : Q.r i <;> rw [he] at h <;> exact h

theorem ordinary1389 (h : Q.k = 0) (g : Factor) (κ : ℝ) (v : InfinitePlace K) :
    g.val * (κ * arch1162 _ (single1389 T Q g) v) = arch510 T Q κ v := by
  have : IsEmpty (Fin Q.k) := by rw [h]; infer_instance
  have hg := g.property.ne'
  have cz : (∑ a, nodeTotal1162 _ ((single1389 T Q g).c a) v (φ v)) = 0 :=
    Finset.sum_eq_zero (fun i _ => Fin.elim0 i)
  unfold arch1162 arch510
  dsimp only
  rw [cz]
  simp only [single1389,Set.mem_range,IsEmpty.exists_iff,ite_false,
    Fintype.sum_empty, add_zero, Fin.sum_univ_one,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  cases he : Q.r i
  · simp only [modeM1162,scaled1165, Band.lo_scale, Band.hi_scale,
      mul_div_mul_left _ _ hg,arg1162]
    have h₁ := (T.band i).pos.ne'
    have h₂ := (T.band i).hi_pos.ne'
    field_simp
    rfl
  · simp only [scaled1165, Band.lo_scale]
    have h₁ := (T.band i).pos.ne'
    field_simp

theorem compare1389 (hG : IsGalois ℚ K) (hT : IsTotallyComplex K)
    (D : Set ℝ) (hD : D.Countable) (hd : Dense D) (κ : ℝ) (hk : 0 < κ)
    (V : Finset (FinPlace K)) (hA : allowed1162 D T)
    (hx : ∀ i x v, 1 < (v : FinPlace K).abv (arg1162 T i x) → v ∈ V)
    (hφ : ∀ v, InfinitePlace.mk (φ v) = v) (h : Q.k = 0) (a : ℝ) (g : Factor) :
    let C := reported1162 (Z₀.coldLab v₀) T [] a 0 g
    let W := fun (v : FinPlace K) => Z₀.mean v κ (fun z =>
      reported1162 (Z₀.thermalLab hk z) T [] a 0 g)
    let C' := fun (v : InfinitePlace K) => reported1162 (Z₀.coldLab v₀) T [] a
      (fun i => match Q.r i with
        | some B => κ * B v
        | none => 0) g
    (∑ v ∈ V, v.place.weight * (C - W v)) ≤
      ∑ v, (Place.inf v).weight * (C' v - C + arch510 T Q κ v) := by
  have b := pointwise1389 D₀ Z₀ v₀ hG hT D hD hd κ hk V 1
    (fun _ => scaled1165 T g 0) (fun _ => allowed1165 T D hA g 0)
    (fun _ => hx) φ hφ (single1389 T Q g) (a / g.val)
  simp only [Fin.sum_univ_one] at b
  have z := mul_le_mul_of_nonneg_left b g.property.le
  rw [Finset.mul_sum, Finset.mul_sum] at z
  simp only [ordinary1165 _ T g 0 a, Mean.mul, ← mul_sub,
    ← ordinary1389 T Q h g κ, ← mul_add, ← mul_left_comm g.val]
  exact z


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pointwise1389
#print axioms Erdos366.Skeleton.Neutral.single1389
#print axioms Erdos366.Skeleton.Neutral.ordinary1389
#print axioms Erdos366.Skeleton.Neutral.compare1389
