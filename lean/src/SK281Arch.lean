import SK281Mean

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


open PowerPrice Finset
open scoped Matrix.Norms.L2Operator BigOperators
variable {K X J I : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
variable (d : PairData181)
local notation "U₀" => system196 d ι₀ (embedding196 K)
open Asymptotic

def average281 (κ q t m n y : ℝ) : ℝ :=
  κ * 𝔼 φ : K →+* ℂ, ∑ k : I, 𝔼 x : X, samplePrice280 P k q t m n y φ x

theorem arch281 (Z : Gauss.Zoom U₀) (κ q t m n y : ℝ) :
    (Asymptotic.mk Z.U fun j : Z.I => (𝔼 φ : K →+* ℂ, κ / (Z.b j:ℝ) * bound280 P q t m n y (Z.b j) φ)) =
      Asymptotic.const Z.U (average281 P κ q t m n y) := by
  rw [mk_eq_const]
  have h := (((rate251 P).comp tendsto_natCast_atTop_atTop).comp Z.tendsto_b).const_mul κ
  rw [mul_zero] at h
  have ha := h.const_add (average281 P κ q t m n y)
  rw [add_zero] at ha
  refine ha.congr (fun j => ?_)
  have hb := Z.b_pos_real j
  simp only [Function.comp_apply,boundMean281,
    average281,← mul_expect,expect_add_distrib,Fintype.expect_const]
  field_simp


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.average281
#print axioms Erdos366.Skeleton.Neutral.arch281
