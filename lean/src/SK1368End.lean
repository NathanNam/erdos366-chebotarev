import SK1367End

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
set_option maxHeartbeats 1510000
variable {m : ℕ} (G : ∀ j, Roots1292 K P₀ m j)
  (Y : ∀ j, Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q))
  (he : ∀ j, (Y j).env = env1276 Q pp U (letters996 P₀ j))
  (hc : ∀ j, (Y j).coeff = array1279 Q pp P₀ U j (G j).w (G j).ι)

attribute [local instance] signChoices1282
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
variable (hne : Nonempty (Ordinary1178 Q) ∨ Nonempty (Fin Q.k))
variable (W : (K →+* ℂ) → ∀ u, Plan692 (edgeVars1286 Q u) (col1276 Q u) (levels1276 Q u))
    (R : ∀ τ u, Run692 K (W τ u) τ)
    (Z : (K →+* ℂ) → ∀ u, Matrix (col1276 Q u) (col1276 Q u) (MvPolynomial (edgeVars1286 Q u) K))


variable (D₀ : PairData181)
  (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)
  (α β δ H : ℝ)
local notation "A₀" => system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K)


open Sensor Profile ProbeCalculus.World
variable (τ : K →+* ℂ) (u : Fin Q.k)

local notation "Ω" => AlgebraicClosure K
local notation "L₀" => Z₀.coldLab v₀


open ProbeCalculus.Internal.Ctx
variable [IsGalois ℚ K]
local notation "N₀" => levels1276 Q u
local notation "D₁" => col1276 Q u
set_option maxHeartbeats 5500000

theorem recombine1368 {ι : Type} {u : Ultrafilter ι}
    {x y d c b s t : Asymptotic u} (h : x - y - d - c ≤ t) (h' : y + d + c - b = s) :
    x - b ≤ s + t := by
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl h)
  rw [← h']
  abel

theorem perturbed1368 (κ₀ : ℝ) (V : Finset (FinPlace K))
    (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (hs : ∀ i v, v ∉ V → (v : FinPlace K).abv ((U i).d:K) = 1)
    (hl : ∀ u, ∀ k : Fin (W τ u).bs.length, ((W τ u).bs.get k).l = freq1186 (Q.c u) (k.val+1))
    (hp : ∀ i, starts1190 (A i) a (pp i)) (hv : v₀.resPrime ∈ P₀) (ha : -a ≤ β) :
    ∀ᶠ off : ℝ in atBot, ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ ε : ℝ, 0 < ε → ∀ H : ℝ, ∀ᶠ S : ℝ in atTop,
    let M := L₀
    Asymptotic.mk M.U (fun j => total1320 Q pp P₀ U S off W R D₀ Z₀ v₀ α β δ H τ κ₀ j -
      subtraction1311 Q pp P₀ U S off M j.1) ≤
      Asymptotic.const M.U (value1365 Q U (a:=a) α δ κ₀ (some τ) M -
        κ₀ * (∑ i, saving1343 Q W τ i) + ε) := by
  have hr := replacement1365 Q pp P₀ U D₀ Z₀ α κ₀ V hu hx hs
  have ho := upper1355 Q pp P₀ U W R D₀ Z₀ v₀ τ
  filter_upwards [hr] with off h₁
  filter_upwards [h₁] with δ h₂ ε hε H
  obtain ⟨C,_,hC⟩ := unshift1349 Q pp P₀ U W R D₀ Z₀ v₀ α δ H τ κ₀ hl hp
  have hε' := half_pos hε
  have hc₀ : Tendsto (fun S : ℝ => C / S) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [h₂ (some τ) v₀ hv 0 (.inl rfl) (ε/2) hε', ho, hC,
    hc₀.eventually (ge_mem_nhds hε')] with S hS h₃ h₄ hsmall M
  obtain ⟨c,hc'⟩ := floor1366 A a S
  obtain ⟨Γ,hΓ,eq,r,hb,hr'⟩ := hS Z₀.t Z₀.t_pos Z₀.tendsto_t
    (fun h => (lt_irrefl _ h).elim) (Z₀.cold v₀) c hc'
    (fun j => placed1314 Q pp P₀ U S W α δ H τ κ₀ (Z₀.b j))
    (fun j i => some (slot1366 Q pp P₀ U (Z₀.b j) i))
    (fun j => placed1366 Q pp P₀ U (Z₀.b j) S W α δ H τ κ₀ hu (Z₀.b_pos j))
  have heq := h₄ c hc' _ Γ _ hΓ
  dsimp only at heq
  erw [eq] at heq
  erw [Asymptotic.mk_sub, h₃ off α β δ H κ₀ ha]
  refine (recombine1368 heq hr').trans ?_
  erw [← map_add (Asymptotic.const M.U),Asymptotic.const_le]
  change value1365 Q U (a:=a) α δ κ₀ (some τ) M + r + _ ≤ _
  have he : C / S ≤ ε/2 := hsmall
  linarith only [he,le_trans (le_abs_self r) hb]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recombine1368
#print axioms Erdos366.Skeleton.Neutral.perturbed1368
