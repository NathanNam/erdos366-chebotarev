import SK1450End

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

def extra1451 (p : L.ι → ℕ) [∀ i, NeZero (p i)] : Read L.series (fun _ => env1162 T) :=
  (X.map (fun z => mask1450 T L a g z p)).toFinset.sup id

theorem pair1451 (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r] (u : Factor) (w : FinPlace K)
      (c : ℝ) (N : ScaledModel w c),
      let Y := extra1451 T N a u X (fun _ => r)
      let Z := extra1451 T N a u X (seq N.U)
      let e := Asymptotic.const N.U (X.length * ε/u.val)
      Y.UB Z e ∧ Z.UB Y e := by
  induction X with
  | nil =>
    refine Eventually.of_forall fun r _ u w c N => ?_
    simp only [extra1451,List.map_nil,List.length_nil,Nat.cast_zero,zero_mul,zero_div,map_zero]
    exact ⟨Read.ub_refl _,Read.ub_refl _⟩
  | cons z xs ih =>
    filter_upwards [ih,approx1450 T a z ε he] with r hr hz
    intro _ u w c N
    have h := hr u w c N
    have k := hz u w c N
    have H (p : N.ι → ℕ) [∀ j, NeZero (p j)] :
        extra1451 T N a u (z :: xs) p =
          mask1450 T N a u z p ⊔ extra1451 T N a u xs p := by
      simp [extra1451]
    simp only [H,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_comm (xs.length : ℝ),add_mul,one_mul,add_div,map_add]
    exact ⟨k.1.sup h.1,k.2.sup h.2⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extra1451
#print axioms Erdos366.Skeleton.Neutral.pair1451
