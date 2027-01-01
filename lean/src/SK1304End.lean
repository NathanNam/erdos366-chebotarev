import SK1303End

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


open Gauss Real Finset PowerPrice OAI.NumberTheory.ExtendedRiemannHypothesis
attribute [local instance] Cone.costs
set_option maxHeartbeats 2300000
set_option maxRecDepth 64000
variable {K B X J Λ : Type} [Field K] [Field B] [Fintype X] [Nonempty X] [Fintype J]
    {ι : J → Type} [∀ j, Fintype (ι j)] (R : Rig K X ι)
    (b : ℕ) (hb : 0 < b) (hs : b^2 ≤ Nat.card X)
    {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (r : ∀ a, D a → Fin (N a+1) → X → K)
    (hr : ∀ a i k x, IsIntegral ℤ (r a i k x))
    (Q : Arena K B) (p : PriceAt B)
    (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ) (S : ℝ)
    (m : (Σ a, D a) → ℝ) (α : ℝ)
    (q : ∀ j, ι j → ℝ)
    (V : View Plane X) (hV : V.Separates) (site : J → Plane)

variable {Base : Type} [Field Base] [NumberField Base]
    {emb : Base →+* K} (sys : Gauss.System emb)
    (r' : ∀ a, D a → Fin (N a+1) → X → K)
    {I : Λ → Type} [∀ a, DecidableEq (D a)] [∀ a, Fintype (I a)]
    (W : ∀ a, Plan692 (I a) (D a) (N a)) {φ : Base →+* ℂ}
    (run : ∀ a, Run692 Base (W a) φ)

theorem arch1304 (M : J → Prop) (μ : J → ℝ) (c κ H : ℝ)
    (a : ∀ i, ι i → ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    let n := last999 b
    let T := raw1172 R b hb hs V hV site
    let e := addFee1158 (D:=D) (N:=N) (n:=n) (auxPay1173 (ι:=ι) M μ c b X)
    let s := change1076 W (mixedRadius1176 (X:=X) M a μ c b) (P:=Mark1106 D n)
    let y := load1107 N n freq t S b (weights1172 q M μ c b ε X) m α ε
    let z := load1107 N n freq t S b (PowerPrice.extend X (PowerPrice.wt q b) 0) m α 0
    let P := fun w => perturbed1167 sys N T r r' n (S^2) b W run
      (state1075 w (s + (b:ℝ) • e) κ b H)
    (Body.view sys.cold.lab V + P y).cost R.env ≤ (Body.view sys.cold.lab V + P z).cost R.env := by
  intro n T e s y z P
  have hc := Body.sep_view (L:=sys.cold.lab) hV
  refine Costs.cost_mono _ (hc.add_right _) (hc.add_right _) (add_le_add le_rfl ?_)
  unfold P perturbed1167
  refine add_le_add ?_ ?_
  · exact state1303 R b hb hs N sys.arena sys.cold freq t S m α q V hV site W
      sys.generic_cold M μ c κ H a he
  · exact le_of_eq rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.arch1304
