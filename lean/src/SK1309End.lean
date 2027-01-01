import SK1308End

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

open Degree
attribute [local instance] Roots1292.field Roots1292.nf Roots1292.gal Degree.penaltyTheory
set_option maxHeartbeats 4700000
variable {m : ℕ} (G : ∀ j, Roots1292 K P₀ m j)
  (Y : ∀ j, Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q))
  (he : ∀ j, (Y j).env = env1276 Q pp U (letters996 P₀ j))
  (hc : ∀ j, (Y j).coeff = array1279 Q pp P₀ U j (G j).w (G j).ι)

attribute [local instance] signChoices1282
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
variable [Nonempty P₀] (hne : Nonempty (Ordinary1178 Q) ∨ Nonempty (Fin Q.k))
variable (W : (K →+* ℂ) → ∀ u, Plan692 (edgeVars1286 Q u) (col1276 Q u) (levels1276 Q u))
    (R : ∀ τ u, Run692 K (W τ u) τ)
    (Z : (K →+* ℂ) → ∀ u, Matrix (col1276 Q u) (col1276 Q u) (MvPolynomial (edgeVars1286 Q u) K))


variable [IsTotallyComplex K]
local notation "Ω" => AlgebraicClosure K
variable (D₀ : PairData181)
local notation "A₀" => system196 D₀ (algebraMap K Ω) (embedding196 K)

include hne in
theorem simulated1309 (Z : Zoom (A₀)) (v₀ : FinPlace K)
    (hφ : ∀ v, InfinitePlace.mk (φ v) = v)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (hu : ∀ i, (U i).cut.I = (given1256 Q i).cut.I)
    (hk : 0 < κ) :
    ∃ β L R₀ : ℝ, 0 ≤ β ∧ -a ≤ β ∧ 0 ≤ L ∧ L ≤ R₀ ∧
    ∀ α ε : ℝ, 0 < ε →
    ∃ (W : (K →+* ℂ) → ∀ u, Plan692 (edgeVars1286 Q u) (col1276 Q u) (levels1276 Q u))
      (R : ∀ τ u, Run692 K (W τ u) τ),
    (∀ τ u, (W τ u).l = freq1186 (Q.c u) 0) ∧
    (∀ τ u (j : Fin (W τ u).bs.length),
      ((W τ u).bs.get j).l = freq1186 (Q.c u) (j.val+1)) ∧
    (∀ τ u, combined1187 Q α τ u (W τ u) =
      nodeTotal1162 A (Q.c u) (InfinitePlace.mk τ) (φ (InfinitePlace.mk τ))) ∧
    (∀ {B : Type} [Field B] [NumberField B] (ι : K →+* B),
      (∑ w : InfinitePlace B, (Place.inf w).weight *
        ∑ u, combined1187 Q α (w.embedding.comp ι) u (W (w.embedding.comp ι) u)) =
      ∑ v : InfinitePlace K, (Place.inf v).weight *
        ∑ u, nodeTotal1162 A (Q.c u) v (φ v)) ∧
    ∀ᶠ H : ℝ in atTop, ∀ᶠ S : ℝ in atTop,
    ∃ (m : ℕ) (G : ∀ j, Roots1292 K P₀ m j)
      (Y : ∀ j, Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q)),
    0 < m ∧
    (∀ j, (Y j).env = env1276 Q pp U (letters996 P₀ j)) ∧
    (∀ j, (Y j).coeff = array1279 Q pp P₀ U j (G j).w (G j).ι) ∧
    ∀ (off δ : ℝ) (V : Finset (FinPlace K)) (η : ℝ), 0 < η → ∀ᶠ j in Z.U,
      inequality1308 Q pp P₀ U S off G Y hne W R D₀ α β δ H κ ε V (Z.b j) (Z.b_pos j)
        ((A₀).lab (Z.cold v₀ j)) (κ * error1297 Q U S α R₀ + η) := by
  obtain ⟨β,L,R₀,hβ,ha,hL,hr,h⟩ := joint1306 Q pp P₀ U hne D₀ Z v₀ hφ hx hu hk
  refine ⟨β,L,R₀,hβ,ha,hL,hr,?_⟩
  intro α ε he
  obtain ⟨W,R,h₀,hl,hN,hW,hf⟩ := h α ε he
  refine ⟨W,R,h₀,hl,hN,hW,?_⟩
  filter_upwards [hf] with H hh
  filter_upwards [hh] with S hs
  obtain ⟨m,G,Y,hm,hY,hc,hs⟩ := hs
  refine ⟨m,G,Y,hm,hY,hc,?_⟩
  intro off δ V η hη
  have h₃ : 0 < η/3 := by positivity
  have hsim := joint1307 Q pp P₀ U S off G Y hne W R D₀ Z v₀ α β δ H κ _ h₃
  have ht := ((tiny1290 Q pp P₀ U κ).comp Z.tendsto_b).eventually (gt_mem_nhds h₃)
  filter_upwards [hs off δ V _ h₃,hsim,ht] with j hj hsim' hsmall
  have cmp := compare1308 Q pp P₀ U S off G Y hne W R D₀ α β δ H κ ε V
    (Z.b j) (Z.b_pos j) _ hj _ _ hsim'.1.1 hsim'.2
  have h' : remainder1290 Q pp P₀ U κ (Z.b j) < η/3 := hsmall
  unfold inequality1308 at cmp ⊢
  dsimp only at cmp ⊢
  exact cmp.trans (add_le_add le_rfl (by linarith only [h']))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.simulated1309
