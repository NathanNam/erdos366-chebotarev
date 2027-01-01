import SK280Major
import SK280Combine
import SK280Payment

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
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I] [DecidableEq I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
variable (d : PairData181)
local notation "U₀" => system196 d ι₀ (embedding196 K)

/-- The unmodified deformation predicate for one joint family of conjugate pairs,
at every positive integer zoom and with a fully specified budget. -/
theorem batchDeformation280 (α κ : ℝ)
    (hi : ∀ k : I, (P.win (0,k)).d = 1) (hj : ∀ k : I, (P.win (1,k)).d = 1)
    (hpi : ∀ k : I, Fintype.card (P.Piece (0,k)) = 1)
    (hpj : ∀ k : I, Fintype.card (P.Piece (1,k)) = 1)
    (hp : ∀ k : I, P.page (0,k) 0 = P.page (1,k) 0)
    (hc : ∀ (k : I) (φ : K →+* ℂ) z,
      φ ((P.win (1,k)).x z : K) = star (φ ((P.win (0,k)).x z : K)))
    {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y) :
    ∀ᶠ T : ℝ in atTop, ∀ ε : ℝ, 0 ≤ ε → ∀ D : ℕ, 0 < D →
      deformation210 P d T D α ε κ (budget280 P d T α κ q t m n y D) := by
  obtain ⟨p,_,hev⟩ := major280 P α hi hj hpi hpj hp hc hq ht hm hn hy
  obtain ⟨M,hM⟩ := hev.exists
  let v := offset280 P α q t m n y
  filter_upwards [payment280 P d κ M v] with T hT
  intro ε hε D hD
  exact combine280 P d T D α ε κ M v D p (bound280 P q t m n y D)
    hε (Nat.cast_pos.mpr hD) (invariant280 P q t m n y D) hT (hM T D hD)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.batchDeformation280
