import SK1368End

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

variable [Nonempty P₀]

theorem arbitrary1369
    (hM : ∀ i, mode1178 Q i = true → (U i).d = 1)
    (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    : ∀ᶠ s : ℝ in atTop,
    ∀ {m : ℕ} (G : ∀ j, Roots1292 K P₀ m j)
      (Y : ∀ j, Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q)),
    (∀ j, (Y j).env = env1276 Q pp U (letters996 P₀ j)) →
    (∀ j, (Y j).coeff = array1279 Q pp P₀ U j (G j).w (G j).ι) →
    ∀ (α δ off β : ℝ), -a ≤ β → ∀ (v : FinPlace K),
    ∀ (κ : ℝ) (t : Z₀.I → ℝ) (ht : ∀ i, 0 < t i)
      (hlim : Tendsto (fun i => (Z₀.b i:ℝ) * t i) Z₀.U (𝓝 κ))
      (hfix : 0 < κ → ∀ i, (Z₀.b i:ℝ) * t i = κ)
      (z : ∀ i, (A₀).Ω v (t i)),
    let L := stage1326 D₀ Z₀ ht hlim hfix z
    let p := fun i => amplitudes1322 Q pp P₀ U s D₀ α δ (Z₀.b i)
    let b := simple1354 Q pp P₀ U s D₀ Z₀ ht hlim hfix z p
    let w := fun u => space1326 Q pp P₀ U s D₀ Z₀ α δ ht hlim hfix z u
    Asymptotic.mk L.U (fun k =>
      original1310 Q pp P₀ U s off G Y hne D₀ α β δ (Z₀.b k.1) (Z₀.b_pos k.1)
        ((A₀).lab (z k.1))) =
      (full1353 Q pp P₀ L U s off b w).price := by
  filter_upwards [installed1352 Q pp P₀ U D₀] with s hs m G Y he hc α δ off β ha v κ t ht hlim hfix z L p b w
  refine Eq.trans ?_ (joint1353 Q pp P₀ L U s off b w).symm
  apply congrArg (Asymptotic.mk L.U)
  funext k
  have h₁ := split1322 Q pp P₀ U s off G Y he hc hne D₀ α β δ hM hu hx
    (Z₀.b k.1) (Z₀.b_pos k.1) ((A₀).lab (z k.1)) ((A₀).generic_lab (z k.1))
  refine h₁.trans ?_
  erw [whole1326 Q pp P₀ U s G D₀ Z₀ α δ ht hlim hfix z k,add_assoc,add_comm _ (direct1322 Q pp P₀ U s D₀ α δ (Z₀.b k.1) ((A₀).lab (z k.1)))]
  exact hs off β ha (Z₀.b k.1) (p k.1) ((A₀).lab (z k.1)) (fun i => w i k)


theorem uniform1369 (V : Finset (FinPlace K))
    (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (hs : ∀ i v, v ∉ V → (v : FinPlace K).abv ((U i).d:K) = 1)
    (hM : ∀ i, mode1178 Q i = true → (U i).d = 1)
    (hp : ∀ i, starts1190 (A i) a (pp i))
    (ha : -a ≤ β) :
    ∀ᶠ off : ℝ in atBot, ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ (v : FinPlace K), v.resPrime ∈ P₀ →
    ∀ k : ℝ, k = 0 ∨ k = κ₀ →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ S : ℝ in atTop,
    ∀ {m : ℕ} (G : ∀ j, Roots1292 K P₀ m j)
      (Y : ∀ j, Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q)),
    (∀ j, (Y j).env = env1276 Q pp U (letters996 P₀ j)) →
    (∀ j, (Y j).coeff = array1279 Q pp P₀ U j (G j).w (G j).ι) →
    ∀ (t : Z₀.I → ℝ) (ht : ∀ i, 0 < t i)
      (hlim : Tendsto (fun i => (Z₀.b i:ℝ) * t i) Z₀.U (𝓝 k))
      (hfix : 0 < k → ∀ i, (Z₀.b i:ℝ) * t i = k)
      (z : ∀ i, (A₀).Ω v (t i)),
    let M := stage1326 D₀ Z₀ ht hlim hfix z

    ∃ e : ℝ, |e| ≤ ε ∧
    Asymptotic.mk M.U (residual1367 Q pp P₀ U S off G Y hne D₀ Z₀ α β δ ht hlim hfix z) =
      Asymptotic.const M.U (value1365 Q U (a:=a) α δ κ₀ none M + e) := by

  have hr := replacement1365 Q pp P₀ U D₀ Z₀ α κ₀ V hu hx hs
  obtain ⟨C,_,hC⟩ := unshift1348 Q pp P₀ U D₀ Z₀ hp
  have ho := arbitrary1369 Q pp P₀ U hne D₀ Z₀ hM hu hx
  filter_upwards [hr] with off h₁
  filter_upwards [h₁] with δ h₂ v hv k hk ε hε
  have hε' := half_pos hε
  have hc₀ : Tendsto (fun S : ℝ => C / S) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [h₂ none v hv k hk (ε/2) hε', ho, hC,
    hc₀.eventually (ge_mem_nhds hε')] with S hS h₃ h₄ hsmall m G Y he hc t ht hlim hfix z M
  obtain ⟨c,hc'⟩ := floor1366 A a S
  obtain ⟨Γ,hΓ,eq,r,hb,hr'⟩ := hS t ht hlim hfix z c hc'
    (fun j => clean1298 Q pp P₀ U (Z₀.b j) S α δ)
    (fun j => slot1366 Q pp P₀ U (Z₀.b j))
    (fun j => clean1366 Q pp P₀ U (Z₀.b j) S α δ κ₀)
  obtain ⟨e,he',heq⟩ := h₄ v hv k t ht hlim hfix z α δ c hc' _ Γ _ hΓ
  refine ⟨r+e,(abs_add_le r e).trans ((add_le_add hb (he'.trans hsmall)).trans
    (le_of_eq (add_halves ε))),?_⟩
  rw [eq] at heq
  unfold residual1367
  erw [Asymptotic.mk_sub, h₃ G Y he hc α δ off β ha v k t ht hlim hfix z,
    ← add_assoc, map_add (Asymptotic.const M.U) (_ + r) e]
  exact recombine1367 heq hr'


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.arbitrary1369
#print axioms Erdos366.Skeleton.Neutral.uniform1369
