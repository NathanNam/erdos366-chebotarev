import SK1158End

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
open Gauss MvPolynomial Real
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
set_option maxHeartbeats 27000000
set_option maxRecDepth 98000

variable {K : Type} [Field K] [NumberField K] (p : PairData181) (κ : ℝ)

/-- A price and its bill must come from the same sampled array at every place.
    In particular there is no assumed comparison between these three outputs. -/
def charged1158 (c₁ : ℝ) (q₁ : FinPlace K → ℝ) (b₁ : ℝ) : Prop :=
  ∃ (Λ : Type) (I D : Λ → Type) (N : Λ → ℕ)
    (_ : Fintype Λ) (_ : ∀ a, Fintype (D a)) (_ : ∀ a, DecidableEq (D a))
    (_ : ∀ a, Fintype (I a)) (_ : ∀ a, DecidableEq (I a))
    (A : Type) (_ : Fintype A) (_ : Nonempty A) (U : Type) (_ : Fintype U)
    (W : U → ∀ a, Plan692 (I a) (D a) (N a)) (x : U → ∀ a, A → ℕ → D a → ℂ)
    (ε : ℝ) (he : 0 < ε) (m : ℕ) (_ : NeZero m) (b : ℕ),
    (trial1158 W x he).choose ≤ m ∧ (trial1158 W x he).choose_spec.choose ≤ b ∧ 0 < b ∧
  ∃ (F J V : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F) (_ : Finite J)
    (_ : Fintype V) (_ : Nonempty V) (ι : K →+* F) (n : ℕ) (H : ℝ)
    (g : InfinitePlace F → U) (ω : F), IsPrimitiveRoot ω m ∧
  ∃ (P : Finset Nat.Primes) (_ : Nonempty P) (w : P → F)
    (hw : ∀ t : P, IsPrimitiveRoot (w t) (gridSize b t.val - 1))
    (f : ∀ a, A → Fin (N a) → D a → F) (hi : ∀ a s j i, IsIntegral ℤ (f a s j i)),
    (∀ v : InfinitePlace F, ∀ a, rev1142 v.embedding (f a) = x (g v) a) ∧
  ∃ C : ℝ, 0 ≤ C ∧ (∀ v : InfinitePlace F, ∀ a s j i, ‖v.embedding (f a s j i)‖ ≤ C) ∧
  ∃ (R : ∀ v a, Run692 K (W (g v) a) (v.embedding.comp ι))
    (Z : InfinitePlace F → ∀ a, Matrix (D a) (D a) (MvPolynomial (I a) K))
    (l : ∀ a, ℕ → D a → ℝ) (α M : ℝ), (∀ a i, 0 < l a 0 i) ∧
    (∀ v a, fit1068 (W (g v) a) (v.embedding.comp ι)
      (middle923 (l a) α) (C+1) ε M (R v a) (Z v a)) ∧
  ∃ (T : Trial F J (Space1149 A D N P b)) (sign : V → J → Bool)
    (radius : (K →+* ℂ) → J → ℝ) (G : (K →+* ℂ) → ℝ),
    T.Arch ι radius G sign ∧ ∃ pay : J → ℝ,
    let r := samples1143 f (word1135 P b w)
    let hr := integral1145 P b w hw f hi
    let c := fun (v : InfinitePlace F) a => mirror1125 v.embedding (r a)
    let Y := actual1120 N T r n H hr ι b (W ∘ g) R Z c
    let s := fun v : InfinitePlace F => change1076 (W (g v)) (radius (v.embedding.comp ι))
      (P:=Mark1106 D n)
    let fee := fee1076 (D:=D) (N:=N) (J:=J) (payment1128 (n:=n) l α b)
    let budget := fun v : InfinitePlace F => G (v.embedding.comp ι) +
      log (Nat.card T.gears.idx)/2 + cost1149 W x b n ε (g v)
    let e := addFee1158 (D:=D) (N:=N) (n:=n) pay
    let T₀ := joint1106 N T r n H hr
  ∃ (jF : F →+* AlgebraicClosure K), jF.comp ι = algebraMap K (AlgebraicClosure K) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∃ y : Layout1106 D N J n → ℝ,
    let S₀ := system196 p ι ((embedding196 K).comp jF)
  ∃ B : InfinitePlace F → Body S₀.cold.lab (Space1149 A D N P b),
    (∀ v, (deform197 T₀ (Y v)).mapCoeff
      (S₀.arena.eval (state1075 y (s v + (b:ℝ) • e) κ b M)) ∈ (B v).lower) ∧
    let S := system196 p (algebraMap K (AlgebraicClosure K)) (embedding196 K)
    let J₀ := (extend197 jF T₀).price S.arena
    let c₀ := J₀ S.cold y
    c₁ = c₀ ∧ q₁ = (fun v => S.mean v (κ/b) (fun q => J₀ (S.lab q) y)) ∧
    b₁ = ∑ v : InfinitePlace F, (Place.inf v).weight *
          ((κ/b) * (log (Nat.card (Space1149 A D N P b))/2 + budget v) +
          ((Body.view S₀.cold.lab T₀.tap + B v).cost T₀.env - c₀) +
          (κ/δ) * (J₀ S.cold (y + (-δ) • (fee + e)) - c₀))

theorem charge1158 (hk : 0 < κ) (V₀ : Finset (FinPlace K))
    {c₁ b₁ : ℝ} {q₁ : FinPlace K → ℝ} (h : charged1158 p κ c₁ q₁ b₁) :
    (∑ v ∈ V₀, v.place.weight * (c₁ - q₁ v)) ≤ b₁ := by
  obtain ⟨Λ,I,D,N,iΛ,iD,dD,iI,dI,A,iA,hA,U,iU,W,x,ε,he,m,im,b,hm,hb,hpos,
    F,J,V,iF,iNF,iG,iJ,iV,hV,ι,n,H,g,ω,hω,P,iP,w,hw,f,hi,hx,C,hc,hf,
    R,Z,l,α,M,hl,hfit,T,sign,radius,G,hT,pay,jF,hj,δ,hδ,y,B,hB,rfl,rfl,rfl⟩ := h
  exact (trial1158 W x he).choose_spec.choose_spec m hm b hb hpos ι n H g ω hω
    P w hw f hi hx C hc hf R Z l α M hl hfit T sign radius G hT pay p jF hj κ δ hk hδ y B hB V₀

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.charged1158
#print axioms Erdos366.Skeleton.Neutral.charge1158
