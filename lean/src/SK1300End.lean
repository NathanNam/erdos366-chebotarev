import SK1299End
import SK1187End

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

variable [IsTotallyComplex K]
local notation "Ω" => AlgebraicClosure K
variable (D₀ : PairData181)
local notation "A₀" => system196 D₀ (algebraMap K Ω) (embedding196 K)

include hne in
theorem together1300 (Z : Zoom (A₀)) (v₀ : FinPlace K)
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
    ∀ (off δ ρ : ℝ), 0 < ρ → ∀ η : ℝ, 0 < η → ∀ᶠ j in Z.U,
      (∀ V₀ : Finset (FinPlace K), comparison1299 Q pp P₀ U S off G Y hne W R
          κ H α ε β δ ρ D₀ V₀ (Z.b j) (Z.b_pos j)) ∧
      let T := trial1297 Q pp P₀ U S off G Y hne β (Z.b j) (Z.b_pos j)
      let y := base1297 Q pp P₀ U S α δ ρ (Z.b j)
      let y₀ := clean1298 Q pp P₀ U (Z.b j) S α δ
      κ/ρ * (T.price (A₀).arena (A₀).cold y₀ -
        T.price (A₀).arena (A₀).cold y) ≤ κ * error1297 Q U S α R₀ + η := by
  have := Algebra.IsAlgebraic.trans ℚ K Ω
  have hv : (A₀).Valid := valid196 (core196 D₀ _ _)
  obtain ⟨β,L,R₀,hβ,ha,hL,hr,hs⟩ :=
    penalty1297 Q pp P₀ U hne Z v₀ hv (fun i => (hu i).ge) hk
  refine ⟨β,L,R₀,hβ,ha,hL,hr,?_⟩
  intro α ε he
  obtain ⟨C,hc,hC⟩ := (bound1285 Q pp).exists
  obtain ⟨W,R,J,h₀,hl,hfit,hN,hW⟩ := programs1187 Q hφ α C ε hc he
  refine ⟨W,R,h₀,hl,hN,hW,?_⟩
  filter_upwards [hfit,eventually_ge_atTop (0:ℝ)] with H hf hH
  have hf₀ := comparisonGrid1299 Q pp P₀ U W R J hφ hx hne κ H α L C ε hk hH hc he h₀ hl hC hf
  filter_upwards [hs,hf₀] with S hS hgrid
  obtain ⟨m₀,b₀,hg⟩ := hgrid hS.1
  let m := m₀+1
  let G := fun j => Classical.choice (field1292 K P₀ m j)
  obtain ⟨Y,hY,hA⟩ := rows1296 Q pp P₀ U G hx
  refine ⟨m,G,Y,Nat.succ_pos _,hY,hA,?_⟩
  intro off δ ρ hρ η hη
  have hp := hS.2 G Y hY hA off α δ ρ hρ η hη
  filter_upwards [Z.tendsto_b.eventually (eventually_ge_atTop b₀),hp] with j hj h
  refine ⟨fun V => hg (Nat.le_succ _) G Y hY hA off β δ ρ hρ D₀ V _ (Z.b_pos j) hj,?_⟩
  dsimp only at h
  rw [cancel1298] at h
  exact h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.together1300
