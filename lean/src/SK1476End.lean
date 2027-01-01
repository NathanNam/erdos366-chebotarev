import SK1475End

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


open scoped BigOperators
open Finset WindowPrice Profile Gauss ScaledModel Erdos366.Chain Erdos366.Register Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 6800000
set_option maxRecDepth 42000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {T : Test1162 K}
    {κ Z : ℝ} {M : ℕ}

variable (F : Family1475 T) (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K)))
    (v₀ : FinPlace K) (X : List (Exact1162 T)) (a : ℝ) (M₀ : Mean Factor)
    (hk : 0 < κ) (V : Finset (FinPlace K))

def extra1476 (κ : ℝ) (v : InfinitePlace K) :=
  ∑ i, if i ∈ used1475 F then 0 else κ *
    (match F.r i with
    | none => modeM1162 T i v.embedding
    | some _ => (T.w i).cut.I.mass * Real.log 5 / (T.band i).lo)

def shift1476 (κ : ℝ) (v : InfinitePlace K) := fun i => match F.r i with
  | some B => κ * B v
  | none => 0

def difference1476 : ℝ :=
  let C := M₀ (reported1162 (Z₀.coldLab v₀) T X a 0)
  let W := fun w : FinPlace K => M₀ (fun u => Z₀.mean w κ fun z =>
    reported1162 (Z₀.thermalLab hk z) T X a 0 u)
  let C' := fun w : InfinitePlace K => M₀
    (reported1162 (Z₀.coldLab v₀) T X a (shift1476 F κ w))
  (∑ w ∈ V, w.place.weight * (C - W w)) -
    ∑ w, (Place.inf w).weight * (C' w - C + extra1476 F κ w)

variable (m : Fin F.q → ℕ) (z : Fin F.q → ℝ)

theorem grouped1476 (hM : ∀ i, 0 < m i) (hz : ∀ i, 0 < z i)
    (hm : ∀ f : Factor → ℝ, Mean.Bdd f → ∀ u : Factor, M₀ (fun a => f (a*u)) = M₀ f)
    (hT : IsTotallyComplex K) (S : Set ℝ) (hS : S.Countable) (hd : Dense S)
    (hA : allowed1162 S T)
    (hX : ∀ t ∈ X, directions1162 S t.c.I ∧ directions1162 S t.c.J)
    (hsup : ∀ i x w, 1 < (w : FinPlace K).abv (arg1162 T i x) → w ∈ V) :
    difference1476 F D₀ Z₀ v₀ X a M₀ hk V ≤ bill1475 F m z κ := by
  obtain ⟨Q,hr,hu,hb⟩ := assemble1475 F m z hk hM hz
  have h := result1424 T Q D₀ Z₀ v₀ a hk V M₀ X
    (all1455 T Q D₀ Z₀ v₀ a X M₀ hk V hm inferInstance hT S hS hd hA hX hsup
      InfinitePlace.mk_embedding)
  have h₁ (v : InfinitePlace K) : offset1417 T Q v κ = shift1476 F κ v := by
    unfold offset1417 shift1476
    rw [hr]
    funext i
    cases F.r i <;> rfl
  have h₂ (v : InfinitePlace K) : arch510 T Q κ v =
      extra1476 F κ v + ∑ i, price510 T (Q.block i) κ v v.embedding := by
    unfold arch510 extra1476
    unfold blockSet1475 at hu
    simp only [hr,hu]
    refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
    cases F.r i <;> rfl
  simp only [h₁,h₂,← add_assoc] at h
  conv_rhs at h =>
    enter [2,v]
    rw [mul_add,mul_sum]
  rw [sum_add_distrib] at h
  rw [sum_comm] at hb
  exact (sub_le_iff_le_add'.mpr h).trans hb


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extra1476
#print axioms Erdos366.Skeleton.Neutral.shift1476
#print axioms Erdos366.Skeleton.Neutral.difference1476
#print axioms Erdos366.Skeleton.Neutral.grouped1476
