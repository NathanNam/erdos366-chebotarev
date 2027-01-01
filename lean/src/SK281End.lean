import SK281Sensor
import SK281Estimate
import SK259End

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
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I] [DecidableEq I] [Nonempty I]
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


/-- The joint score has the endpoint term of Spectral 3360–3379.
The exponential penalty can be made arbitrarily small. -/
theorem debit281 (Z : Gauss.Zoom U₀) (v₀ : FinPlace K) {κ : ℝ} (hk : 0 < κ)
    (hi : ∀ k : I, (P.win (0,k)).d = 1) (hj : ∀ k : I, (P.win (1,k)).d = 1)
    (hpi : ∀ k : I, Fintype.card (P.Piece (0,k)) = 1)
    (hpj : ∀ k : I, Fintype.card (P.Piece (1,k)) = 1)
    (hp : ∀ k : I, P.page (0,k) 0 = P.page (1,k) 0)
    (hc : ∀ (k : I) (φ : K →+* ℂ) z,
      φ ((P.win (1,k)).x z : K) = star (φ ((P.win (0,k)).x z : K)))
    {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y)
    (hw₀ : ∀ k, P.weight (0,k) = q+m) (hw₁ : ∀ k, P.weight (1,k) = t+n)
    (hr₀ : ∀ k, Sensor.ratio (P.base (0,k)) = q/(q+m))
    (hr₁ : ∀ k, Sensor.ratio (P.base (1,k)) = t/(t+n))
    (hE : (𝔼 k : I, 𝔼 φ : K →+* ℂ, 𝔼 x : X, ‖φ ((P.win (0,k)).x x : K)‖^2) + 1 ≤ y^2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ (V : Finset (FinPlace K))
      (g : ∀ v, Z.Z v κ → ℝ),
    (∀ v ∈ V, Mean.Bdd (g v)) →
    (∀ v ∈ V, ∀ z, const Z.U (g v z) ≤
      frozen Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) -
      warm Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) z) →
    (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
      κ * (Fintype.card I * (target259 q t m n y + terminal259 q t)) + ε := by
  intro ε hε
  obtain ⟨α,hα⟩ := fade259 κ (Fintype.card I * (q+t+m+n)) (half_pos hε)
  filter_upwards [jointSensor281 P d Z v₀ (α:=α) hk hi hj hpi hpj hp hc hq ht hm hn hy
    (ε/2) (half_pos hε)] with T hT
  intro V g hb hg
  refine (hT V g hb hg).trans ?_
  have he := estimate281 P (α:=α) hk hq ht hm hn hy hw₀ hw₁ hr₀ hr₁ hE
  linarith only [hα,he]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.debit281
