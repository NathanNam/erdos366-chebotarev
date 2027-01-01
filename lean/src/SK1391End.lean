import SK1390End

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

theorem cold1391 (X : List (Exact1162 T)) (a : ℝ) (δ : Fin T.m → ℝ) :
    Mean.Bdd (reported1162 (Z₀.coldLab v₀) T X a δ) := by
  obtain ⟨B,hB⟩ := uniform1390 T v₀ 0 X a δ
  exact ⟨B,hB (Z₀.coldLab v₀)⟩

theorem warm1391 (X : List (Exact1162 T)) (a : ℝ)
    (v : FinPlace K) {κ : ℝ} (hk : 0 < κ) :
    Mean.Bdd (fun g => Z₀.mean v κ (fun z =>
      reported1162 (Z₀.thermalLab hk z) T X a 0 g)) := by
  obtain ⟨B,hB⟩ := uniform1390 T v κ X a 0
  exact ⟨B,fun g => (Z₀.mean v κ).abs_le fun z => hB (Z₀.thermalLab hk z) g⟩

theorem average1391 {Y : Type} (M : Mean Y)
    (V : Finset (FinPlace K)) (C : Y → ℝ)
    (W : FinPlace K → Y → ℝ) (C' : InfinitePlace K → Y → ℝ)
    (A : InfinitePlace K → ℝ) (hc : Mean.Bdd C)
    (hw : ∀ v, Mean.Bdd (W v)) (hc' : ∀ v, Mean.Bdd (C' v))
    (h : ∀ g, (∑ v ∈ V, v.place.weight * (C g - W v g)) ≤
      ∑ v, (Place.inf v).weight * (C' v g - C g + A v)) :
    (∑ v ∈ V, v.place.weight * (M C - M (W v))) ≤
      ∑ v, (Place.inf v).weight * (M (C' v) - M C + A v) := by
  have b := M.mono
    (Mean.Bdd.sum V (fun v g => v.place.weight * (C g - W v g))
      (fun v _ => (hc.sub (hw v)).smul _))
    (Mean.Bdd.sum univ (fun v g => (Place.inf v).weight * (C' v g - C g + A v))
      (fun v _ => (((hc' v).sub hc).add (.const _)).smul _)) h
  simpa only [Mean.sum,Mean.mul,Mean.add,Mean.sub,Mean.const] using b

theorem ordinary1391 (hG : IsGalois ℚ K) (hT : IsTotallyComplex K)
    (D : Set ℝ) (hD : D.Countable) (hd : Dense D) (κ : ℝ) (hk : 0 < κ)
    (V : Finset (FinPlace K)) (hA : allowed1162 D T)
    (hx : ∀ i x v, 1 < (v : FinPlace K).abv (arg1162 T i x) → v ∈ V)
    (hφ : ∀ v, InfinitePlace.mk (φ v) = v) (h : Q.k = 0) (a : ℝ) (M : Mean Factor) :
    let C := M (reported1162 (Z₀.coldLab v₀) T [] a 0)
    let W := fun (v : FinPlace K) => M (fun g => Z₀.mean v κ (fun z =>
      reported1162 (Z₀.thermalLab hk z) T [] a 0 g))
    let C' := fun (v : InfinitePlace K) => M (reported1162 (Z₀.coldLab v₀) T [] a
      (fun i => match Q.r i with
        | some B => κ * B v
        | none => 0))
    (∑ v ∈ V, v.place.weight * (C - W v)) ≤
      ∑ v, (Place.inf v).weight * (C' v - C + arch510 T Q κ v) := by
  apply average1391 M V _ _ _ _ (cold1391 T D₀ Z₀ v₀ [] a 0)
    (fun v => warm1391 T D₀ Z₀ [] a v hk)
    (fun _ => cold1391 T D₀ Z₀ v₀ [] a _)
  exact compare1389 T Q D₀ Z₀ v₀ hG hT D hD hd κ hk V hA hx hφ h a


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cold1391
#print axioms Erdos366.Skeleton.Neutral.warm1391
#print axioms Erdos366.Skeleton.Neutral.average1391
#print axioms Erdos366.Skeleton.Neutral.ordinary1391
