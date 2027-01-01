import SK1288End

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
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (U : ∀ i, Win K (signal1256 Q i))
    (b : ℕ) (w : P₀ → F) (e : K →+* F)
open Gauss PowerPrice Erdos366.Noise
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators


variable (S c off : ℝ)
open Erdos366.Chain Erdos366.Head Erdos366.Sim

theorem square1289 (j : ℕ) (hj : 0 < j) : last999 j + 1 = j^2 := by
  rw [last999,← Nat.cast_pow,Nat.ceil_natCast]
  exact Nat.sub_add_cancel (Nat.one_le_pow 2 j hj)

theorem overhead1289 (D : Type) [Fintype D] :
    Tendsto (fun j : ℕ => overhead1122 D (last999 j) / j) atTop (𝓝 0) := by
  have hl : Tendsto (fun j : ℕ => log j / j) atTop (𝓝 (0:ℝ)) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun j : ℕ => (1:ℝ)/j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (hh.add (hl.const_mul 2)).const_mul (Fintype.card D : ℝ)
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  rw [overhead1122,square1289 j hj,Nat.cast_pow,log_pow]
  push_cast
  ring

variable (W : (K →+* ℂ) → ∀ u, Plan692 (edgeVars1286 Q u) (col1276 Q u) (levels1276 Q u))
def leading1289 (τ : K →+* ℂ) (ε : ℝ) :=
  ∑ u, (half1140 (N:=levels1276 Q) (I:=edgeVars1286 Q) (D:=col1276 Q)
    u (W τ u) (input1187 Q τ u) + ε + ε)

def extra1289 (j : ℕ) := ∑ u, overhead1122 (col1276 Q u) (last999 j) / j

theorem charge1289 (τ : K →+* ℂ) (ε : ℝ) (hb : 0 < b) :
    cost1149 W (data1285 Q pp) b (last999 b) ε τ / b =
      leading1289 Q W τ ε + extra1289 Q b := by
  rw [cost1286,cost1149,leading1289,extra1289,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [add_div,mul_div_cancel_left₀ _ (by positivity : (b:ℝ) ≠ 0)]

theorem small1289 : Tendsto (extra1289 Q) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (s:=univ) (f:=fun u (j : ℕ) =>
    overhead1122 (col1276 Q u) (last999 j) / j) (fun u _ => overhead1289 (col1276 Q u))
  rw [sum_const_zero] at h
  exact h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.square1289
#print axioms Erdos366.Skeleton.Neutral.overhead1289
#print axioms Erdos366.Skeleton.Neutral.leading1289
#print axioms Erdos366.Skeleton.Neutral.extra1289
#print axioms Erdos366.Skeleton.Neutral.charge1289
#print axioms Erdos366.Skeleton.Neutral.small1289
