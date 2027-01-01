import SK1452End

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

open SectorTap Asymptotic
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (a : ℝ) (g : Factor)
    (y : Exact1162 T) (m : ℕ) [NeZero m]

variable (X : List (Exact1162 T)) (δ : Fin T.m → ℝ)

local notation "F₀" => append1452 T m X
local notation "Q₀" => inherit1452 T Q m X

theorem change1453 {R U : Read L.series (fun _ => env1162 T)} (C : ℝ)
    (hr : Asymptotic.const L.U (st R.cost) = R.cost)
    (hu : Asymptotic.const L.U (st U.cost) = U.cost)
    (h : R.UB U (Asymptotic.const L.U (C/g.val))) :
    g.val * st R.cost - g.val * st U.cost ≤ C := by
  have he : st R.cost ≤ st U.cost + C/g.val := by
    rw [← Asymptotic.const_le (u:=L.U),map_add]
    exact hr.le.trans (h.cost.trans (add_le_add hu.ge le_rfl))
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr he) g.property.le).trans_eq
    (mul_div_cancel₀ _ g.property.ne')

theorem report1453 (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r] (u : Factor) (w : FinPlace K)
      (c : ℝ) (N : ScaledModel w c) [N.WindowLaws] (η : Fin T.m → ℝ),
      |reported1162 N (append1452 T r X) [] a η u - reported1162 N T X a η u| ≤
        X.length * ε := by
  filter_upwards [pair1451 T a X ε he] with r h
  intro _ u w c N _ η
  have hi := h u w c N
  have hf := standard1439 (append1452 T r X) N [] a η u
  have hx := standard1439 T N X a η u
  refine abs_sub_le_iff.mpr ⟨change1453 T N u (R:=raw1439 N (append1452 T r X) [] a η u) (U:=raw1439 N T X a η u) _ hf hx ?_,change1453 T N u (U:=raw1439 N (append1452 T r X) [] a η u) (R:=raw1439 N T X a η u) _ hx hf ?_⟩
  · exact (hi.1.sup_left (raw1439 N T [] a η u)).mono (finite1452 T N a u r X η).le
      (exact1452 T N a u X η).ge
  · exact (hi.2.sup_left (raw1439 N T [] a η u)).mono (exact1452 T N a u X η).le
      (finite1452 T N a u r X η).ge


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.change1453
#print axioms Erdos366.Skeleton.Neutral.report1453
