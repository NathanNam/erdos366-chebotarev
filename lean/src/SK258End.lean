import SK258Limit
import SK257End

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

/-- The pair comparison after paying for the actual deformation.
The input g is still any admissible lower estimate for the warm debit. -/
theorem pairSensor258 (Z : Gauss.Zoom U₀) (v₀ : FinPlace K) {α κ : ℝ} (hk : 0 < κ)
    (hi : (P.win 0).d = 1) (hj : (P.win 1).d = 1)
    (hpi : Fintype.card (P.Piece 0) = 1) (hpj : Fintype.card (P.Piece 1) = 1)
    (hp : P.page 0 0 = P.page 1 0)
    (hc : ∀ (φ : K →+* ℂ) z, φ ((P.win 1).x z : K) = star (φ ((P.win 0).x z : K)))
    {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ (V : Finset (FinPlace K))
      (g : ∀ v, Z.Z v κ → ℝ),
    (∀ v ∈ V, Mean.Bdd (g v)) →
    (∀ v ∈ V, ∀ z, const Z.U (g v z) ≤
      frozen Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) -
      warm Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) z) →
    (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
      average258 P κ q t m n y - gain258 P α κ q t m n y + ε +
        κ * ∑ i, P.weight i * lossRate α := by
  intro ε hε
  filter_upwards [sensor210 P d Z v₀, limit258 P d Z v₀ α κ q t m n y ε hε,
    pairDeformation257 P d α κ hi hj hpi hpj hp hc hq ht hm hn hy] with T hs hl hd
  intro V g hb hg
  exact hs V α κ hk g hb hg (fun _ D => budget257 P d T α κ q t m n y D) _
    (fun _ _ => hl.upper) (fun δ hδ D hD => hd δ hδ.le D hD)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pairSensor258
