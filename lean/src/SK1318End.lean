import SK1317End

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


def series1318 (j : ℕ) (p : ∀ i, coords1262 Q i → D₀.r.field)
    (s : Ordinary1178 Q) (z : bundle1279 Q pp P₀ U j) :=
  let η : K →+* D₀.r.field := (A₀).arena.emb.comp (algebraMap K Ω)
  let word : letters996 P₀ j → D₀.r.field := fun x => (A₀).arena.emb (symbol996 P₀ j Ω x)
  p s (pick1261 (mode1178 Q s) 0) * η ((U s).x ((pp s.1.1).pr (z.1.1 s.1.1))) +
  p s (pick1261 (mode1178 Q s) 1) * η ((U s).d : K) * (∑ i, word ((z.1.2 s).1 i)) +
  p s (pick1261 (mode1178 Q s) 2) * word ((z.1.2 s).2 0)

include hc in
theorem ordinary1318
    (hM : ∀ i, mode1178 Q i = true → (U i).d = 1)
    (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (j : ℕ) (p : ∀ i, coords1262 Q i → D₀.r.field) (s : Ordinary1178 Q) :
    let A₁ := system196 D₀ (G j).ι ((embedding196 K).comp (G j).σ)
    (Y j).signal A₁.arena.emb p s = series1318 Q pp P₀ U D₀ j p s := by
  intro A₁
  have ha : mode1178 Q s = true → (U s).d = 1 ∧ (U s).cut.J = (U s).cut.I := by
    intro h
    refine ⟨hM s h,?_⟩
    rw [hu]
    exact (active1178 Q s h).1
  have hw (z : letters996 P₀ j) : A₁.arena.emb (word1135 P₀ j (G j).w z) =
      (A₀).arena.emb (symbol996 P₀ j Ω z) :=
    congrArg (A₀).arena.emb (word1160 (G j).σ P₀ j (G j).w (G j).matchRoot z)
  have he : A₁.arena.emb.comp (G j).ι = (A₀).arena.emb.comp (algebraMap K Ω) :=
    congrArg (RingHom.comp (A₀).arena.emb) (G j).comp
  funext z
  rw [signal1290 Q pp P₀ U j (G j).w (G j).ι A₁.arena.emb (Y j) (hc j) p s ha (hx s) z]
  simp only [he,hw]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.series1318
#print axioms Erdos366.Skeleton.Neutral.ordinary1318
