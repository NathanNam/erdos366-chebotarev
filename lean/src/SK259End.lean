import SK259Estimate
import SK258End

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
variable {K X J : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J (Fin 2) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
variable (d : PairData181)
local notation "U₀" => system196 d ι₀ (embedding196 K)
open Asymptotic


theorem fade259 (κ R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, κ * (R * Real.exp (-2*α)/2) < ε := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (κ*R/2)
  rw [mul_zero] at h
  obtain ⟨u,hu⟩ := (h.eventually (gt_mem_nhds hε)).exists
  refine ⟨u/2,?_⟩
  rw [show (-2:ℝ)*(u/2) = -u by ring]
  convert hu using 1
  ring

/-- The actual score has the endpoint term of Spectral 3360–3379.
The exponential penalty can be made arbitrarily small. -/
theorem debit259 (Z : Gauss.Zoom U₀) (v₀ : FinPlace K) {κ : ℝ} (hk : 0 < κ)
    (hi : (P.win 0).d = 1) (hj : (P.win 1).d = 1)
    (hpi : Fintype.card (P.Piece 0) = 1) (hpj : Fintype.card (P.Piece 1) = 1)
    (hp : P.page 0 0 = P.page 1 0)
    (hc : ∀ (φ : K →+* ℂ) z, φ ((P.win 1).x z : K) = star (φ ((P.win 0).x z : K)))
    {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y)
    (hw₀ : P.weight 0 = q+m) (hw₁ : P.weight 1 = t+n)
    (hr₀ : Sensor.ratio (P.base 0) = q/(q+m)) (hr₁ : Sensor.ratio (P.base 1) = t/(t+n))
    (hE : (𝔼 φ : K →+* ℂ, 𝔼 x : X, ‖φ ((P.win 0).x x : K)‖^2) + 1 ≤ y^2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ (V : Finset (FinPlace K))
      (g : ∀ v, Z.Z v κ → ℝ),
    (∀ v ∈ V, Mean.Bdd (g v)) →
    (∀ v ∈ V, ∀ z, const Z.U (g v z) ≤
      frozen Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) -
      warm Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) z) →
    (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
      κ * (target259 q t m n y + terminal259 q t) + ε := by
  intro ε hε
  obtain ⟨α,hα⟩ := fade259 κ (q+t+m+n) (half_pos hε)
  filter_upwards [pairSensor258 P d Z v₀ (α:=α) hk hi hj hpi hpj hp hc hq ht hm hn hy
    (ε/2) (half_pos hε)] with T hT
  intro V g hb hg
  refine (hT V g hb hg).trans ?_
  have he := estimate259 P (α:=α) hk hq ht hm hn hy hw₀ hw₁ hr₀ hr₁ hE
  rw [mul_add κ] at he
  linarith only [hα,he]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fade259
#print axioms Erdos366.Skeleton.Neutral.debit259
