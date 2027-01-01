import SK1364End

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
local notation "N" => levels1276 Q u


local notation "L₀" => stage1326 D₀ Z₀ ht hlim hfix z

open ProbeCalculus.Internal.Ctx
variable (κ₀ : ℝ) (o : Option (K →+* ℂ))

def value1365 (M : ScaledModel v κ) :=
  let x := base1263 Q U (arg1178 Q Unit) κ₀ α o
  let y := tail1263 Q U κ₀ o
  let Δ := tilt1263 Q κ₀ δ o
  (∑ i, value1162 M (A i) a (Δ i)) -
    ∑ i, correction1361 (v:=v) (κ:=κ) Q U x y (tilt1257 Q Δ) i

theorem replacement1365 (V : Finset (FinPlace K))
    (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (hs : ∀ i v, v ∉ V → (v : FinPlace K).abv ((U i).d:K) = 1) :
    ∀ᶠ off : ℝ in atBot, ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ (o : Option (K →+* ℂ)) (v : FinPlace K), v.resPrime ∈ P₀ →
    ∀ k : ℝ, k = 0 ∨ k = κ₀ →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ S : ℝ in atTop, ∀ (t : Z₀.I → ℝ) (ht : ∀ i, 0 < t i)
      (hlim : Tendsto (fun i => (Z₀.b i:ℝ) * t i) Z₀.U (𝓝 k))
      (hfix : 0 < k → ∀ i, (Z₀.b i:ℝ) * t i = k)
      (z : ∀ i, (A₀).Ω v (t i)) (c : ℝ), (∀ i, c + ((A i).level:ℝ)*S ≤ a) →
    let M := stage1326 D₀ Z₀ ht hlim hfix z
    ∀ {ν : Z₀.I → Type} [∀ j, Finite (ν j)]
      (w : ∀ j, ν j → ℝ) (m : ∀ j, labels1262 Q → ν j),
    (∀ j i r, w j (m j ⟨i,r⟩) =
       scores1263 Q U (arg1178 Q Unit) κ₀ α δ S o i r / Z₀.b j) →
    let p := fun j i r => (A₀).arena.x (w j) (m j ⟨i,r⟩)
    let b := simple1354 Q pp P₀ U S D₀ Z₀ ht hlim hfix z p
    let Γ := context1353 Q pp P₀ M U S off b
    let y := fun j => (Prod.fst : whole1273 Q pp U (alphabet998 M P₀ j) → _)
    let base := Asymptotic.mk M.U (fun j => subtraction1311 Q pp P₀ U S off M j.1)
    ∃ R : ProbeCalculus.Internal.Ctx M.series (fun j => whole1273 Q pp U (alphabet998 M P₀ j)),
      (sheets1254 pp M (shifts1256 A a S c)).Ext R y ∧
      R.shift (fun _ => up c) = Γ ∧ ∃ e : ℝ, |e| ≤ ε ∧
      Γ.price + R.eval (cascades1257 Q pp M S c) y +
        (∑ i, charge1336 M S (Q.c i) P₀) - base =
      Asymptotic.const M.U (value1365 Q U (a:=a) α δ κ₀ o M + e) := by
  have h := states1264 (F:=Ω) Q pp P₀ U (arg1178 Q Unit) V hu hx hs κ₀ α
  filter_upwards [h] with off h₁
  filter_upwards [h₁] with δ h₂ o v hv k hk ε hε
  filter_upwards [h₂ o v hv k hk ε hε] with S hS t ht hlim hfix z c hc M ν hf w m hw p b Γ y base
  let _ : ∀ k : M.I, Finite (ν k) := hf
  let x := base1263 Q U (arg1178 Q Unit) κ₀ α o
  let q := tail1263 Q U κ₀ o
  let Δ := tilt1263 Q κ₀ δ o
  let f := fun r => coeff1262 Q M (fun _ => (A₀).arena) w m r
  let T := ordinary1253 P₀ M (A₀).arena.emb U (band1178 Q) (oldTop1256 Q) a
    (fun _ => off) x q (tilt1257 Q Δ) (readOff1256 Q pp M) S (site1257 Q (a:=a) S c)
    (f 0) (f 1) (f 2)
  let D := sheets1254 pp M (shifts1256 A a S c)
  let R₀ := attach1247 (joined1248 T) D (fun _ => id)
  have he : R₀.shift (fun _ => up c) = Γ :=
    restored1359 Q pp P₀ U S c off D₀ Z₀ ht hlim hfix z x q (tilt1257 Q Δ) p
  refine ⟨R₀,extension1247 (joined1248 T) D (fun _ => id),he,?_⟩
  obtain ⟨r,hr,eq⟩ := hS M (A₀).arena.emb c hc (Γ:=D) (fun _ => id)
    (by exact ext_refl D)
    (cascades1257 Q pp M S c) (fun _ => (A₀).arena) w m
    (.of_forall fun i => (A₀).generic_lab (z i)) (.of_forall hw)
  have hq := balance1362 Q pp P₀ M U S c off x q Δ R₀ hc (fun _ => rfl) r eq
  have hd : ∀ u i, Q.r u i = none → Δ u i = 0 := by
    intro u i hi
    simp only [Δ,tilt1263,raise1259,hi]
  refine ⟨r,hr,?_⟩
  rw [he,bill1364 Q pp M S c Δ hd hc,← map_sub,← map_add] at hq
  rw [add_comm (extra1195 pp S c),add_sub_add_right_eq_sub] at hq
  exact hq


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.value1365
#print axioms Erdos366.Skeleton.Neutral.replacement1365
