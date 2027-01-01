import SK1327End
import SK1174End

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

variable {t : Z₀.I → ℝ} (ht : ∀ i, 0 < t i)
    (hlim : Tendsto (fun i => (Z₀.b i:ℝ) * t i) Z₀.U (𝓝 κ))
    (hfix : 0 < κ → ∀ i, (Z₀.b i:ℝ) * t i = κ)
    (z : ∀ i, (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K)).Ω v (t i))
local notation "N₀" => levels1276 Q u


local notation "L₀" => stage1326 D₀ Z₀ ht hlim hfix z

def levels1328 (k : Fin (N₀+1) × col1276 Q u) :=
  height961 (levels1162 (Q.c u) S) (clock967 (N:=N₀) (start1162 (Q.c u) S) S) k.1 k.2

theorem installed1328 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in atTop,
    ∀ (v : FinPlace K), v.resPrime ∈ P₀ →
    ∀ (κ : ℝ) (t : Z₀.I → ℝ) (ht : ∀ i, 0 < t i)
      (hlim : Tendsto (fun i => (Z₀.b i:ℝ) * t i) Z₀.U (𝓝 κ))
      (hfix : 0 < κ → ∀ i, (Z₀.b i:ℝ) * t i = κ)
      (z : ∀ i, (A₀).Ω v (t i)),
    let L := stage1326 D₀ Z₀ ht hlim hfix z
    ∀ (T : L.ι → Type) [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
      (Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun j => T (m,j)))
      (p : ∀ j, T j → sample1254 pp),
    let r := fun j x l => (pp l).pr (p j x l)
    extends1162 L s Δ A r →
    ∀ (α δ : ℝ),
    let q := space1326 Q pp P₀ U s D₀ Z₀ α δ ht hlim hfix z u
    let H := fun j => (q j).comap
      (fun y : T j × (Fin (N₀+1) × col1276 Q u → alphabet998 L P₀ j) => (p j y.1,y.2))
    let sen := fun m => sensor1037 (Q.c u).sector (fun j => alphabet998 L P₀ (m,j))
      (levels1328 Q s u) (Δ m) (fun j => H (m,j))
    ∀ᶠ d : ℝ in atBot, compare1162 (Q.c u) L s P₀ L.u sen
      (windows1162 (Q.c u) L (A₀).arena.emb s Δ r (algebraMap K Ω) d) (fun x => |x|) C := by
  obtain ⟨C,hC,h⟩ := installed1174 Q P₀ (algebraMap K Ω) u
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with s hs v hv κ t ht hlim hfix z L T _ _ Δ p r he α δ q H sen
  let V := train1326 Q pp P₀ U s D₀ Z₀ α δ u
  have hH : H = row1325 Q P₀ s u L (A₀).arena.emb T r V := by
    funext j
    exact (natural1327 Q P₀ s u L (A₀).arena.emb (fun _ => sample1254 pp)
      (fun _ x l => (pp l).pr (x l)) V T p j).symm
  dsimp only [sen]
  rw [hH]
  exact hs v hv κ L (A₀).arena.emb T Δ r he (A₀).arena.var
    (fun j => (A₀).generic_lab (z j))
    (fun j => PowerPrice.Var (bundle1279 Q pp P₀ U (Z₀.b j)) (coords1262 Q))
    (fun j => last999 (Z₀.b j)) (fun i => freq1186 (Q.c i))
    (fun i => start1162 (Q.c i) s) (on1186 (Q.c u)) rfl 0
    (fun j => PowerPrice.extend (bundle1279 Q pp P₀ U (Z₀.b j))
      (PowerPrice.wt (initial1263 Q δ s) (Z₀.b j)) 0)
    (fun j => fee1106 (D:=col1276 Q) (fun _ => 1) α (Z₀.b j))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.levels1328
#print axioms Erdos366.Skeleton.Neutral.installed1328
