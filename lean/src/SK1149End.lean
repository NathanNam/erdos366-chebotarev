import SK1148End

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
abbrev Space1149 (A : Type) (D : Λ → Type) (N : Λ → ℕ) (P : Finset Nat.Primes) (b : ℕ) :=
  A × Box1143 D N (letters996 P b)

def cost1149 (b n : ℕ) (ε : ℝ) (d : U) :=
  ∑ a, ((b:ℝ) * (half1140 a (W d a) (x d a) + ε + ε) + overhead1122 (D a) n)

theorem complex1149 {ε : ℝ} (he : 0 < ε) :
    ∃ m₀ b₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ b ≥ b₀, 0 < b →
    ∀ {F K J V : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Field K]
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
    ∀ (T : Trial F J (Space1149 A D N P b)) (sign : V → J → Bool)
      (radius : (K →+* ℂ) → J → ℝ) (G : (K →+* ℂ) → ℝ),
    T.Arch ι radius G sign →
    let r := samples1143 f (word1135 P b w)
    let hr := integral1145 P b w hw f hi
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
      ∃ h : V × Rot1148 N m → Space1149 A D N P b → ℝ, (∀ j u, 0 ≤ h j u + 0) ∧
        (𝔼 j, 𝔼 u, h j u) ≤ budget v ∧
        ∀ j u, (∑ᶠ k, ‖eval₂Hom v.embedding (fun o => v.embedding (lift209 (χ j) o) * z o)
          (Y v u k)‖^2) ≤ exp (2*h j u) := by
  obtain ⟨m₀,b₀,h⟩ := simultaneous1146 W x he
  refine ⟨m₀,b₀,?_⟩
  intro m im hm b hb hpos F K J V iF iNF iGal iK iV hnV ι n H g ω hω
    P iP w hw f hi hx C hc hf R Z l α M hl hfit T sign radius G hT
    r hr c Y χ s fee budget v z hz
  refine average1148 N T r n H hr ι b (W ∘ g) R Z v l α hpos hl (hfit v)
    ω hω sign radius G hT z hz (bound1145 P b w hw f v.embedding hc (hf v))
    (fun a => half1140 a (W (g v) a) (x (g v) a) + ε) ?_
  intro k
  exact h m hm b hb n g v ω hω (fun _ => sign1147 (sign k)) z
    (radius (v.embedding.comp ι)) M (payment1128 l α b) hz P w hw f (hx v)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Space1149
#print axioms Erdos366.Skeleton.Neutral.cost1149
#print axioms Erdos366.Skeleton.Neutral.complex1149
