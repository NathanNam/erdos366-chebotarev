import SK1305End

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


theorem absorb1306 (A B : ℝ) (hA : 0 ≤ A) (hk : 0 < κ) {η : ℝ} (he : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℝ, κ/ρ * z ≤ B + η/2 →
      (A + κ/ρ) * z ≤ B + η := by
  have ht : Continuous (fun r : ℝ => (1 + A*r/κ) * (B+η/2)) := by fun_prop
  have hh := (ht.tendsto 0).eventually (gt_mem_nhds
    (show (1 + A*0/κ) * (B+η/2) < B+η by simp; linarith))
  have hs : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨ρ,hρ,hr⟩ := (hs.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ρ,hρ,fun z hz => ?_⟩
  have eq : (A + κ/ρ) * z = (1 + A*ρ/κ) * (κ/ρ * z) := by
    field_simp
    ring
  rw [eq]
  exact (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 1 + A*ρ/κ)).trans hr.le

def direct1306 (κ H α ε β δ B : ℝ) (d : PairData181) (V₀ : Finset (FinPlace K))
    (j : ℕ) (hj : 0 < j) :=
  let T := sumTrial1296 Q pp P₀ U S off G Y β j hj
    (size1281 Q pp P₀ U j (Classical.arbitrary P₀) hne)
    (separated1296 Q pp P₀ U S off β j)
  let g := fun v : InfinitePlace (G j).F => v.embedding.comp (G j).ι
  let r := samples1143 (D:=col1276 Q) (N:=levels1276 Q)
    (lift1280 Q pp P₀ U j (G j).ι) (word1135 P₀ j (G j).w)
  let hr := integral1145 (D:=col1276 Q) (N:=levels1276 Q) P₀ j (G j).w (G j).hw
    (lift1280 Q pp P₀ U j (G j).ι) (allIntegral1296 Q pp P₀ U G j)
  let c := fun (v : InfinitePlace (G j).F) u => mirror1125 v.embedding (r u)
  let s := fun v : InfinitePlace (G j).F => change1076 (W (g v)) (radius1291 Q pp P₀ U j α (g v))
    (P:=Mark1106 (col1276 Q) (last999 j))
  let e := addFee1158 (D:=col1276 Q) (N:=levels1276 Q) (n:=last999 j)
    (auxPay1173 (ι:=coords1262 Q) (modes1297 Q) (mass1297 Q U)
      (α+1/2) j (bundle1279 Q pp P₀ U j))
  let T₀ := joint1106 (levels1276 Q) T r (last999 j) (S^2) hr
  let y := clean1298 Q pp P₀ U j S α δ
  let S₀ := system196 d (G j).ι ((embedding196 K).comp (G j).σ)
  let B' := fun v : InfinitePlace (G j).F =>
    perturbed1167 S₀ (levels1276 Q) T r (c v) (last999 j) (S^2) j (W (g v)) (R (g v))
      (state1075 y (s v + (j:ℝ) • e) κ j H)
  let A₀ := system196 d (algebraMap K (AlgebraicClosure K)) (embedding196 K)
  let J₀ := (trial1297 Q pp P₀ U S off G Y hne β j hj).price A₀.arena
  let c₀ := J₀ A₀.cold y
  (∑ v ∈ V₀, v.place.weight * (c₀ - A₀.mean v (κ/j) (fun h => J₀ (A₀.lab h) y))) ≤
    (∑ v : InfinitePlace (G j).F, (Place.inf v).weight *
      (κ * ((∑ i, effective1288 Q i / 2) + leading1289 Q W (g v) ε) +
       remainder1290 Q pp P₀ U κ j +
       ((Body.view S₀.cold.lab T₀.tap + B' v).cost T₀.env - c₀))) +
      B

variable [IsTotallyComplex K]
local notation "Ω" => AlgebraicClosure K
variable (D₀ : PairData181)
local notation "A₀" => system196 D₀ (algebraMap K Ω) (embedding196 K)

include hne in
theorem joint1306 (Z : Zoom (A₀)) (v₀ : FinPlace K)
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
      direct1306 Q pp P₀ U S off G Y hne W R κ H α ε β δ
        (κ * error1297 Q U S α R₀ + η) D₀ V (Z.b j) (Z.b_pos j) := by
  obtain ⟨β,L,R₀,hβ,ha,hL,hr,h⟩ := together1300 Q pp P₀ U hne D₀ Z v₀ hφ hx hu hk
  refine ⟨β,L,R₀,hβ,ha,hL,hr,?_⟩
  intro α ε he
  obtain ⟨W,R,h₀,hl,hN,hW,hf⟩ := h α ε he
  refine ⟨W,R,h₀,hl,hN,hW,?_⟩
  filter_upwards [hf] with H hh
  filter_upwards [hh] with S hs
  obtain ⟨m,G,Y,hm,hY,hc,hs⟩ := hs
  refine ⟨m,G,Y,hm,hY,hc,?_⟩
  intro off δ V η hη
  have hA : 0 ≤ (∑ v ∈ V, v.place.weight) + 1 :=
    add_nonneg (sum_nonneg fun v _ => v.place.weight_pos.le) zero_le_one
  obtain ⟨ρ,hρ,hz⟩ := absorb1306 _ (κ * error1297 Q U S α R₀) hA hk hη
  filter_upwards [hs off δ ρ hρ (η/2) (half_pos hη)] with j hj
  have hcomp := remove1305 Q pp P₀ U S off G Y hne W R κ H α ε β δ ρ D₀ V
    (Z.b j) (Z.b_pos j) hu hρ.le (hj.1 V)
  exact hcomp.2.trans (add_le_add le_rfl (hz _ hj.2))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.absorb1306
#print axioms Erdos366.Skeleton.Neutral.direct1306
#print axioms Erdos366.Skeleton.Neutral.joint1306
