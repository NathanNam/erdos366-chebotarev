import SK1343End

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

theorem restore1344 {ι : Type} {u : Ultrafilter ι} {a b c d e : Asymptotic u}
    (f : Asymptotic u) (h : a-b-c-d ≤ e) : a-b-d+f ≤ c+f+e := by
  rw [sub_right_comm] at h
  have h' := add_le_add (sub_le_iff_le_add.mp h) (le_refl f)
  exact h'.trans_eq (by abel)

theorem retained1344 (κ : ℝ)
    (hl : ∀ k : Fin (W τ u).bs.length, ((W τ u).bs.get k).l = freq1186 (Q.c u) (k.val+1))
    (hp : ∀ i, starts1190 (A i) a (pp i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℝ in atTop,
    let L := L₀
    ∀ (c : ℝ), (∀ i, c + ((A i).level:ℝ)*s ≤ a) →
    ∀ (T : L.ι → Type) [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
      (Γ : ProbeCalculus.Internal.Ctx L.series T) (y : ∀ j, T j → sample1254 pp),
    (sheets1254 pp L (shifts1256 A a s c)).Ext Γ y →
    ∀ V : Read L.series (fun _ => pageEnv1195 pp),
    let J := raw1343 Q pp P₀ U s W R D₀ Z₀ v₀ α δ H τ u κ
    let t' := fun _ : L.ι => up c
    amount1247 (attach1247 (move1338 J (-t')) Γ y) (fun j x => y j x.1) V -
      amount1247 Γ y (V ⊔ req1336 L pp s c (Q.c u)) ≤
        (charge1336 L s (Q.c u) P₀ + drift1338 J (-t')) +
          Asymptotic.const L.U (-(κ * saving1343 Q W τ u) + B/s) := by
  obtain ⟨B,hB,h⟩ := single1343 Q pp P₀ U W R D₀ Z₀ v₀ α δ H τ u κ hl hp
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with s hs L c hc T _ _ Γ y he V J t'
  have hy : Γ.Assigns (fun _ => pageEnv1195 pp) y :=
    (assigned1254 pp L _ (fun i => sub_nonneg.mpr (hc i))).ext he
  let V₀ : ProbeCalculus.Internal.Read L.series (fun _ => pageEnv1195 pp) := V
  let Λ := Γ.request V₀.rep y
  have h₁ := hs c hc _ Λ (fun j x => y j x.1) (he.trans (Γ.request_ext V₀.rep y))
  erw [retained1338 J Γ y t' V (req1336 L pp s c (Q.c u)) hy]
  exact restore1344 (drift1338 J (-t')) h₁


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.restore1344
#print axioms Erdos366.Skeleton.Neutral.retained1344
