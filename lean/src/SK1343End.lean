import SK1342End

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

def saving1343 :=
   ∑ i, ∑ j : Fin ((W τ u).bs.length+1), masses1186 (Q.c u) j.val i *
     track691 (W τ u).bs (W τ u).e (W τ u).ρ i j

def raw1343 (κ : ℝ) :=
  fresh1330 (Q.c u).sector (alphabet998 (L₀) P₀) (levels1328 Q S u)
    (pulled1342 Q pp P₀ U S W R D₀ Z₀ v₀ α δ H τ u κ)

theorem single1343 (κ : ℝ)
    (hl : ∀ k : Fin (W τ u).bs.length, ((W τ u).bs.get k).l = freq1186 (Q.c u) (k.val+1))
    (hp : ∀ i, starts1190 (A i) a (pp i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℝ in atTop,
    let L := L₀
    ∀ (c : ℝ), (∀ i, c + ((A i).level:ℝ)*s ≤ a) →
    ∀ (T : L.ι → Type) [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
      (Γ : ProbeCalculus.Internal.Ctx L.series T) (y : ∀ j, T j → sample1254 pp),
    (sheets1254 pp L (shifts1256 A a s c)).Ext Γ y →
    let J := raw1343 Q pp P₀ U s W R D₀ Z₀ v₀ α δ H τ u κ
    let Λ := Γ.shift (fun _ => up c)
    (attach1247 J Λ y).price - Λ.price - charge1336 L s (Q.c u) P₀ -
      Γ.eval (req1336 L pp s c (Q.c u)) y ≤
        Asymptotic.const L.U (-(κ * saving1343 Q W τ u) + B/s) := by
  obtain ⟨F,B,hF,hB,h⟩ := installed1314 Q pp P₀ U W R D₀ Z₀ v₀ α δ H τ u κ hl
  refine ⟨(Q.c u).sector.mass * B, mul_nonneg (Q.c u).sector.mass_pos.le hB,?_⟩
  filter_upwards [h,eventually_ge_atTop 0,eventually_ge_atTop (-a)] with s hs hS ha
  intro L c hc T _ _ Γ y he J Λ
  obtain ⟨Δ,hΔ⟩ := ProbeCalculus.Internal.Ctx.slices_exists (u:=L.u)
    (L:=fun m => (L.lab m).series) Λ
  have h₁ := extension1334 L pp s c he hp hΔ
  have h₂ := hs T Δ (fun j x i => (pp i).pr (y j x i)) h₁
  refine upper1341 L pp s c he (Q.c u) (algebraMap K Ω) (A₀).arena.emb rfl hc hΔ P₀
    (pulled1342 Q pp P₀ U s W R D₀ Z₀ v₀ α δ H τ u κ) (levels1328 Q s u)
    F (-(κ * saving1343 Q W τ u) + (Q.c u).sector.mass * B/s) hF hS ha ?_
  erw [extend1342 Q pp P₀ U s W R D₀ Z₀ v₀ α δ H τ u κ T y]
  exact h₂


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.saving1343
#print axioms Erdos366.Skeleton.Neutral.raw1343
#print axioms Erdos366.Skeleton.Neutral.single1343
