import SK1383End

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
set_option maxHeartbeats 1350000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (Page₀₀ : Finset Nat.Primes) (M : ScaledModel v κ) (ι₀ : F →+* M.B)

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable (U : ∀ i, Win K (signal1256 Q i)) (L : Type) 
    (S c off : ℝ)


variable {T : Test1162 K} (Page₀ : Page1181 T a) (δ₀ : Fin T.m → ℝ)

def capacity1384 (T : Test1162 K) :=
  ∑ i, (T.w i).cut.J.mass * (T.band i).width

theorem excess1384 (x y : Fin T.m → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (h : ∀ i, x i - y i ≤ δ) :
    (shifted1194 Page₀ M x a).UB (shifted1194 Page₀ M y a)
      (Asymptotic.const M.U (δ * capacity1384 T)) := by
  unfold shifted1194 capacity1384
  rw [windows1181 T a M x Page₀.localMap,windows1181 T a M y Page₀.localMap,mul_sum,map_sum]
  apply Read.UB.sup_left
  refine Read.ub_finset_sup (e:=fun i => Asymptotic.const M.U
    (δ * ((T.w i).cut.J.mass * (T.band i).width))) (fun i _ => ?_)
  let w := (T.w i).pull Page₀.localMap
  rw [show δ * ((T.w i).cut.J.mass * (T.band i).width) =
    w.cut.J.mass * ((T.band i).len * 0 + δ * (T.band i).width) by
      change δ * ((T.w i).cut.J.mass * _) = (T.w i).cut.J.mass * _
      ring]
  apply w.read_ub_excess M (a:=0) (b:=δ)
  · exact fun r hr => add_nonneg le_rfl (div_nonneg hδ ((T.band i).mem_pos hr).le)
  · intro r hr
    have ht := div_le_div_of_nonneg_right (h i) ((T.band i).mem_pos hr).le
    rw [sub_div] at ht
    rw [add_div,add_div]
    linarith only [ht]

include Page₀ in
theorem change1384 (x y : Fin T.m → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (h : ∀ i, x i - y i ≤ δ) :
    value1162 M T a x - value1162 M T a y ≤ δ * capacity1384 T := by
  have hl := (excess1384 M Page₀ x y δ hδ h).cost
  rw [exact1364 M Page₀ x (le_refl a), exact1364 M Page₀ y (le_refl a),
    ← map_add, Asymptotic.const_le, charge1194 Page₀ M x (le_refl a),
    charge1194 Page₀ M y (le_refl a)] at hl
  linarith only [hl]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.capacity1384
#print axioms Erdos366.Skeleton.Neutral.excess1384
#print axioms Erdos366.Skeleton.Neutral.change1384
