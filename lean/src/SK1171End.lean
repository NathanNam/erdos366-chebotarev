import SK1171Trial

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


open Finset Erdos366.Sim Erdos366.Noise
open scoped BigOperators
set_option maxHeartbeats 9500000
set_option maxRecDepth 96000
variable {Λ : Type} {I D : Λ → Type} {N : Λ → ℕ}
    [Fintype Λ] [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    {A : Type} [Fintype A] [Nonempty A]
    {U : Type} [Fintype U]
    (W : U → ∀ a, Plan692 (I a) (D a) (N a))
    (x : U → ∀ a, A → ℕ → D a → ℂ)

open Gauss MvPolynomial Real

open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open OAI.NumberTheory.Transcendence.Arith
set_option maxHeartbeats 14500000

theorem finite1171 {K : Type} [Field K] [NumberField K] (freq : ∀ a, ℕ → D a → ℝ)
    (κ M C₀ L : ℝ) (hk : 0 < κ) (hM : 0 ≤ M)
    (h₀ : ∀ v a, (W v a).l = freq a 0)
    (hl : ∀ v a (j : Fin (W v a).bs.length), ((W v a).bs.get j).l = freq a (j.val+1))
    (hp : ∀ a (j : Fin (N a+1)) i, 0 < freq a j.val i)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ t : Λ → ℝ, (∀ a, t a ≤ L*S) →
    ∃ m₀ b₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ b ≥ b₀, 0 < b →
    ∀ {F J V Ξ : Type} [Fintype Ξ] [Nonempty Ξ] [Field F] [NumberField F] [IsGalois ℚ F] [Finite J]
      [Fintype V] [Nonempty V] (ι : K →+* F) (n : ℕ), n+1 = b^2 →
    ∀       (g : InfinitePlace F → U) (ω : F), IsPrimitiveRoot ω m →
    ∀ (P : Finset Nat.Primes) [Nonempty P] (w : P → F)
      (hw : ∀ t : P, IsPrimitiveRoot (w t) (gridSize b t.val - 1)),
    ∀ (f : ∀ a, A → Fin (N a) → D a → F)
      (hi : ∀ a s j i, IsIntegral ℤ (f a s j i)),
    (∀ v : InfinitePlace F, ∀ a, rev1142 v.embedding (f a) = x (g v) a) →
    ∀ C : ℝ, 0 ≤ C → (∀ v : InfinitePlace F, ∀ a s j i, ‖v.embedding (f a s j i)‖ ≤ C) →
    ∀ (R : ∀ v a, Run692 K (W (g v) a) (v.embedding.comp ι))
      (Z : InfinitePlace F → ∀ a, Matrix (D a) (D a) (MvPolynomial (I a) K)),
      (∀ v a, fit1068 (W (g v) a) (v.embedding.comp ι)
        (fun _ => C₀) (C+1) ε M (R v a) (Z v a)) →
    ∀ (T : Trial F J (Space1149 (A × Ξ) D N P b)) (sign : V → J → Bool)
      (radius : (K →+* ℂ) → J → ℝ) (G : (K →+* ℂ) → ℝ),
    T.Arch ι radius G sign → ∀ pay : J → ℝ,
    let r := samples1143 (old1171 (H:=Ξ) f) (word1135 P b w)
    let hr := integral1145 P b w hw (old1171 (H:=Ξ) f) (fun a u => hi a u.1)
    let c := fun (v : InfinitePlace F) a => mirror1125 v.embedding (r a)
    let H := S^2
    let s := fun v : InfinitePlace F => change1076 (W (g v)) (radius (v.embedding.comp ι))
      (P:=Mark1106 D n)
    let q := payment1128 (D:=D) (n:=n) (fun _ _ _ => 1) C₀ b
    let fee := fee1076 (D:=D) (N:=N) (J:=J) q
    let budget := fun v : InfinitePlace F => G (v.embedding.comp ι) +
      log (Nat.card T.gears.idx)/2 + cost1149 W x b n ε (g v)
    let e := addFee1158 (D:=D) (N:=N) (n:=n) pay
    let T₀ := joint1106 N T r n H hr
    ∀ (d : PairData181) (jF : F →+* AlgebraicClosure K),
    jF.comp ι = algebraMap K (AlgebraicClosure K) →
    ∀ δ : ℝ, 0 < δ → ∀ u : J → ℝ,
    let y := common1076 (N:=N) freq t S b δ u q
    let S₀ := system196 d ι ((embedding196 K).comp jF)
    let B := fun v : InfinitePlace F => perturbed1167 S₀ N T r (c v) n H b (W (g v)) (R v)
      (state1075 y (s v + (b:ℝ) • e) κ b M)
    ∀ V₀ : Finset (FinPlace K),
      let A₀ := system196 d (algebraMap K (AlgebraicClosure K)) (embedding196 K)
      let J₀ := (extend197 jF T₀).price A₀.arena
      let c₀ := J₀ A₀.cold y
      (∑ v ∈ V₀, v.place.weight * (c₀ - A₀.mean v (κ/b) (fun q => J₀ (A₀.lab q) y))) ≤
        ∑ v : InfinitePlace F, (Place.inf v).weight *
          ((κ/b) * (log (Nat.card (Space1149 (A × Ξ) D N P b))/2 + budget v) +
          ((Body.view S₀.cold.lab T₀.tap + B v).cost T₀.env - c₀) +
          (κ/δ) * (J₀ A₀.cold (y + (-δ) • (fee + e)) - c₀)) := by
  obtain ⟨m₀,b₀,h⟩ := trial1171 W x he
  filter_upwards [direct1167 (K:=K) N W freq κ M L hk.le hM h₀ hl hp] with S hS
  intro t ht
  refine ⟨m₀,b₀,?_⟩
  intro m im hm b hb hpos F J V Ξ iB nB iF iNF iGal iJ iV hnV ι n hn g ω hω
    P iP w hw f hi hx C hc hf R Z hfit T sign radius G hT pay
    r hr c H s q fee budget e T₀ d jF hj δ hδ u y S₀ B V₀
  let l : ∀ a, ℕ → D a → ℝ := fun _ _ _ => 1
  have hfit' : ∀ v a, fit1068 (W (g v) a) (v.embedding.comp ι)
      (middle923 (l a) C₀) (C+1) ε M (R v a) (Z v a) := by
    intro v a
    rw [show middle923 (l a) C₀ = (fun _ => C₀) from funext (headRate1170 C₀)]
    exact hfit v a
  have hmemb := hS t ht b n hn F _ J ι S₀ g R Z (fun v a => (hfit v a).1) T r c H hr
    u pay (fun v => radius (v.embedding.comp ι)) l C₀ δ hδ.le
  exact h (Ξ:=Ξ) m hm b hb hpos ι n H g ω hω P w hw f hi hx C hc hf R Z l C₀ M
    (fun _ _ => zero_lt_one) hfit' T sign radius G hT pay d jF hj κ δ hk hδ y B hmemb V₀


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.finite1171
