import SK1492ScaleEnd
import SK1492Bill
import SK1492Directions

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
set_option maxHeartbeats 5400000
set_option maxRecDepth 32000
variable {K X : Type} [Field K] [NumberField K] {A : Env X}

variable [IsGalois ℚ K] (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K)))
    (v₀ : FinPlace K) (sys : WindowPrice.System K)

theorem insert1492 (hT : IsTotallyComplex K)
    (h₂ : stepTwo1492 D₀ Z₀ v₀ sys) [Finite X] [Nonempty X]
    (t t' : Test K A) (b b' : Sheet1492 K) {κ : ℝ} (hk : 0 < κ)
    (F : Finset (FinPlace K)) (hb : b.models t) (hb' : b'.models t')
    (ha : b.admissible F) (hd : below1492 b b' κ) :
    (∑ v ∈ F, v.place.weight * (sys.C.cost t - (sys.W v κ).cost t)) ≤
      sys.C.cost t' - sys.C.cost t +
        (aggregate1478 b.F κ explicit1486 + extraBill1492 b κ) := by
  obtain ⟨⟨R,hR,hr,hu,hx⟩,hs⟩ := ha
  have h := ((proof51 D₀ Z₀ v₀).1 b.T b.F b.taps 0 reversed1492 κ hk F
    reverseMean1492 hT R hR hr hu hx hs).2.1
  let C := sys.C.cost t
  let C' := fun w : InfinitePlace K =>
    reversed1492 (reported1162 (Z₀.coldLab v₀) b.T b.taps 0 (shift1476 b.F κ w))
  have hc := h₂ t b hb
  have hd' (w : InfinitePlace K) : C' w ≤ sys.C.cost t' := by
    rw [(h₂ t' b' hb').1]
    exact Erdos366.PacketCosts.dilation.mono
      ((cold1391 b.T D₀ Z₀ v₀ b.taps 0 (shift1476 b.F κ w)).comp rev1492)
      ((cold1391 b'.T D₀ Z₀ v₀ b'.taps 0 0).comp rev1492)
      (hd v₀ _ w)
  have hu' : (∑ w, (Place.inf w).weight * (C' w - C + extra1476 b.F κ w)) ≤
      (sys.C.cost t' - C) + extraBill1492 b κ := by
    simp only [mul_add,sum_add_distrib]
    refine add_le_add (le_trans (sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub (hd' w) (le_refl C)) (Place.inf w).weight_pos.le) ?_) le_rfl
    exact (places1471 (K:=K) (fun _ => sys.C.cost t' - C)).symm.le.trans (by simp)
  unfold difference1476 at h
  dsimp only at h
  simp only [← hc.1,← hc.2 _ κ hk] at h
  exact (sub_le_iff_le_add.mp h).trans ((add_le_add le_rfl hu').trans_eq (by dsimp [C]; ring))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.insert1492
