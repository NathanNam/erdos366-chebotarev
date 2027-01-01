import SK1171Uniform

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


section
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
theorem complex1171 {ε : ℝ} (he : 0 < ε) :
    ∃ m₀ b₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ b ≥ b₀, 0 < b →
    ∀ {F K J V Ξ : Type} [Fintype Ξ] [Nonempty Ξ] [Field F] [NumberField F] [IsGalois ℚ F] [Field K]
      [Fintype V] [Nonempty V] (ι : K →+* F) (n : ℕ) (H : ℝ)
      (g : InfinitePlace F → U) (ω : F), IsPrimitiveRoot ω m →
    ∀ (P : Finset Nat.Primes) [Nonempty P] (w : P → F)
      (hw : ∀ t : P, IsPrimitiveRoot (w t) (gridSize b t.val - 1)),
    ∀ (f : ∀ a, A → Fin (N a) → D a → F)
      (hi : ∀ a s j i, IsIntegral ℤ (f a s j i)),
    (∀ v : InfinitePlace F, ∀ a, rev1142 v.embedding (f a) = x (g v) a) →
    ∀ C : ℝ, 0 ≤ C → (∀ v : InfinitePlace F, ∀ a s j i, ‖v.embedding (f a s j i)‖ ≤ C) →
    ∀ (R : ∀ v a, Run692 K (W (g v) a) (v.embedding.comp ι))
      (Z : InfinitePlace F → ∀ a, Matrix (D a) (D a) (MvPolynomial (I a) K))
      (l : ∀ a, ℕ → D a → ℝ) (α M : ℝ), (∀ a i, 0 < l a 0 i) →
      (∀ v a, fit1068 (W (g v) a) (v.embedding.comp ι)
        (middle923 (l a) α) (C+1) ε M (R v a) (Z v a)) →
    ∀ (T : Trial F J (Space1149 (A × Ξ) D N P b)) (sign : V → J → Bool)
      (radius : (K →+* ℂ) → J → ℝ) (G : (K →+* ℂ) → ℝ),
    T.Arch ι radius G sign →
    let r := samples1143 (old1171 (H:=Ξ) f) (word1135 P b w)
    let hr := integral1145 P b w hw (old1171 (H:=Ξ) f) (fun a u => hi a u.1)
    let c := fun (v : InfinitePlace F) a => mirror1125 v.embedding (r a)
    let Y := actual1120 N T r n H hr ι b (W ∘ g) R Z c
    let χ := turns1148 (D:=D) N n (m:=m) ω sign
    let s := fun v : InfinitePlace F => change1076 (W (g v)) (radius (v.embedding.comp ι))
      (P:=Mark1106 D n)
    let fee := fee1076 (D:=D) (N:=N) (J:=J) (payment1128 (n:=n) l α b)
    let budget := fun v : InfinitePlace F => G (v.embedding.comp ι) +
      log (Nat.card T.gears.idx)/2 + cost1149 W x b n ε (g v)
    ∀ (v : InfinitePlace F) (z : Option (Layout1106 D N J n) → ℂ),
      (∀ j, ‖z j‖ = exp (j.elim (-M) (fun i => s v i - b*fee i))) →
      ∃ h : V × Rot1148 N m → Space1149 (A × Ξ) D N P b → ℝ, (∀ j u, 0 ≤ h j u + 0) ∧
        (𝔼 j, 𝔼 u, h j u) ≤ budget v ∧
        ∀ j u, (∑ᶠ k, ‖eval₂Hom v.embedding (fun o => v.embedding (lift209 (χ j) o) * z o)
          (Y v u k)‖^2) ≤ exp (2*h j u) := by
  obtain ⟨m₀,b₀,h⟩ := uniform1171 W x he
  refine ⟨m₀,b₀,?_⟩
  intro m im hm b hb hpos F K J V Ξ iB nB iF iNF iGal iK iV hnV ι n H g ω hω
    P iP w hw f hi hx C hc hf R Z l α M hl hfit T sign radius G hT
    r hr c Y χ s fee budget v z hz
  refine average1148 N T r n H hr ι b (W ∘ g) R Z v l α hpos hl (hfit v)
    ω hω sign radius G hT z hz (bound1145 P b w hw (old1171 (H:=Ξ) f) v.embedding hc (fun a u => hf v a u.1))
    (fun a => half1140 a (W (g v) a) (x (g v) a) + ε) ?_
  intro k
  exact h (H:=Ξ) m hm b hb n g v ω hω (fun _ => sign1147 (sign k)) z
    (radius (v.embedding.comp ι)) M (payment1128 l α b) hz P w hw f (hx v)
end

section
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

theorem trial1171 {ε : ℝ} (he : 0 < ε) :
    ∃ m₀ b₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ b ≥ b₀, 0 < b →
    ∀ {F K J V Ξ : Type} [Fintype Ξ] [Nonempty Ξ] [Field F] [NumberField F] [IsGalois ℚ F] [Field K] [NumberField K] [Finite J]
      [Fintype V] [Nonempty V] (ι : K →+* F) (n : ℕ) (H : ℝ)
      (g : InfinitePlace F → U) (ω : F), IsPrimitiveRoot ω m →
    ∀ (P : Finset Nat.Primes) [Nonempty P] (w : P → F)
      (hw : ∀ t : P, IsPrimitiveRoot (w t) (gridSize b t.val - 1)),
    ∀ (f : ∀ a, A → Fin (N a) → D a → F)
      (hi : ∀ a s j i, IsIntegral ℤ (f a s j i)),
    (∀ v : InfinitePlace F, ∀ a, rev1142 v.embedding (f a) = x (g v) a) →
    ∀ C : ℝ, 0 ≤ C → (∀ v : InfinitePlace F, ∀ a s j i, ‖v.embedding (f a s j i)‖ ≤ C) →
    ∀ (R : ∀ v a, Run692 K (W (g v) a) (v.embedding.comp ι))
      (Z : InfinitePlace F → ∀ a, Matrix (D a) (D a) (MvPolynomial (I a) K))
      (l : ∀ a, ℕ → D a → ℝ) (α M : ℝ), (∀ a i, 0 < l a 0 i) →
      (∀ v a, fit1068 (W (g v) a) (v.embedding.comp ι)
        (middle923 (l a) α) (C+1) ε M (R v a) (Z v a)) →
    ∀ (T : Trial F J (Space1149 (A × Ξ) D N P b)) (sign : V → J → Bool)
      (radius : (K →+* ℂ) → J → ℝ) (G : (K →+* ℂ) → ℝ),
    T.Arch ι radius G sign → ∀ pay : J → ℝ,
    let r := samples1143 (old1171 (H:=Ξ) f) (word1135 P b w)
    let hr := integral1145 P b w hw (old1171 (H:=Ξ) f) (fun a u => hi a u.1)
    let c := fun (v : InfinitePlace F) a => mirror1125 v.embedding (r a)
    let Y := actual1120 N T r n H hr ι b (W ∘ g) R Z c
    let s := fun v : InfinitePlace F => change1076 (W (g v)) (radius (v.embedding.comp ι))
      (P:=Mark1106 D n)
    let fee := fee1076 (D:=D) (N:=N) (J:=J) (payment1128 (n:=n) l α b)
    let budget := fun v : InfinitePlace F => G (v.embedding.comp ι) +
      log (Nat.card T.gears.idx)/2 + cost1149 W x b n ε (g v)
    let e := addFee1158 (D:=D) (N:=N) (n:=n) pay
    let T₀ := joint1106 N T r n H hr
    ∀ (d : PairData181) (jF : F →+* AlgebraicClosure K),
    jF.comp ι = algebraMap K (AlgebraicClosure K) →
    ∀ κ δ : ℝ, 0 < κ → 0 < δ → ∀ y : Layout1106 D N J n → ℝ,
    let S₀ := system196 d ι ((embedding196 K).comp jF)
    ∀ B : InfinitePlace F → Body S₀.cold.lab (Space1149 (A × Ξ) D N P b),
      (∀ v, (deform197 T₀ (Y v)).mapCoeff
        (S₀.arena.eval (state1075 y (s v + (b:ℝ) • e) κ b M)) ∈ (B v).lower) →
    ∀ V₀ : Finset (FinPlace K),
      let S := system196 d (algebraMap K (AlgebraicClosure K)) (embedding196 K)
      let J₀ := (extend197 jF T₀).price S.arena
      let c₀ := J₀ S.cold y
      (∑ v ∈ V₀, v.place.weight * (c₀ - S.mean v (κ/b) (fun q => J₀ (S.lab q) y))) ≤
        ∑ v : InfinitePlace F, (Place.inf v).weight *
          ((κ/b) * (log (Nat.card (Space1149 (A × Ξ) D N P b))/2 + budget v) +
          ((Body.view S₀.cold.lab T₀.tap + B v).cost T₀.env - c₀) +
          (κ/δ) * (J₀ S.cold (y + (-δ) • (fee + e)) - c₀)) := by
  obtain ⟨m₀,b₀,h⟩ := complex1171 W x he
  refine ⟨m₀,b₀,?_⟩
  intro m im hm b hb hpos F K J V Ξ iB nB iF iNF iGal iK iNK iJ iV hnV ι n H g ω hω
    P iP w hw f hi hx C hc hf R Z l α M hl hfit T sign radius G hT pay
    r hr c Y s fee budget e T₀ d jF hj κ δ hk hδ y S₀ B hB V₀
  let χ := turns1148 (D:=D) N n (m:=m) ω sign
  have hA := h (Ξ:=Ξ) m hm b hb hpos ι n H g ω hω P w hw f hi hx C hc hf R Z l α M hl hfit T sign radius G hT
  refine concrete209 d ι jF hj χ (valid1148 N n ω hω sign) T₀ Y hk
    (Nat.cast_pos.mpr hpos) hδ y (fee + e) (fun v => s v + (b:ℝ) • e) (fun _ => M) budget 0 B
    (specialize1120 N T r n H hr ι b (W ∘ g) R Z c) hB ?_ V₀
  intro v z hz
  apply hA v z
  change ∀ j, ‖z j‖ = exp (j.elim (-M) (fun i =>
    (s v + (b:ℝ) • e) i - b * (fee + e) i)) at hz
  rw [radius1158] at hz
  exact hz
end


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.complex1171
#print axioms Erdos366.Skeleton.Neutral.trial1171
