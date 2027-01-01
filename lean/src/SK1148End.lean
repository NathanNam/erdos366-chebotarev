import SK1147End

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


open Gauss MvPolynomial Erdos366.Hermite
set_option maxHeartbeats 5600000
set_option maxRecDepth 80000
variable {Λ X F J : Type} [Field F] [NumberField F] [Fintype Λ] {D : Λ → Type} [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (T : Trial F J X)
    (r : ∀ a, D a → Fin (N a+1) → X → F) (n : ℕ) (H : ℝ)
    (hr : ∀ a i k u, IsIntegral ℤ (r a i k u))
local notation "ν₀" => Layout1106 D N J n
local notation "T₀" => joint1106 N T r n H hr
variable {K : Type} [Field K] (ι : K →+* F)
    {I : Λ → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (D a)] (b : ℕ)
    (W : InfinitePlace F → ∀ a, Plan692 (I a) (D a) (N a))
    (R : ∀ v a, Run692 K (W v a) (v.embedding.comp ι))
    (Z : InfinitePlace F → ∀ a, Matrix (D a) (D a) (MvPolynomial (I a) K))

open Real Erdos366.Change
variable [IsGalois ℚ F] (v : InfinitePlace F) (l : ∀ a, ℕ → D a → ℝ)
    (α : ℝ) {A ε M : ℝ}
    (hb : 0 < b) (hl : ∀ a i, 0 < l a 0 i)
    (hf : ∀ a, fit1068 (W v a) (v.embedding.comp ι)
      (middle923 (l a) α) A ε M (R v a) (Z v a))
local notation "c₀" => fun (w : InfinitePlace F) a => mirror1125 w.embedding (r a)

open Finset
open scoped BigOperators
variable [Fintype X] [Nonempty X] {V : Type} [Fintype V] [Nonempty V]
    {m : ℕ} [NeZero m] (ω : F) (hw : IsPrimitiveRoot ω m)
    (sign : V → J → Bool)
    (radius : (K →+* ℂ) → J → ℝ) (G : (K →+* ℂ) → ℝ)
    (hT : T.Arch ι radius G sign)
abbrev Rot1148 (N : Λ → ℕ) (m : ℕ) := ∀ a, Fin (N a) → Fin m

def turns1148 (j : V × Rot1148 N m) : ν₀ → F :=
  phase1132 ω j.2 (sign1147 (sign j.1))

omit [NumberField F] [IsGalois ℚ F] [Fintype Λ] [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)] [Fintype V] [Nonempty V] in
include hw in
theorem valid1148 (j : V × Rot1148 N m) :
    phases209 (turns1148 (D:=D) N n ω sign j) :=
  torsion1132 ω j.2 _ hw (NeZero.pos m) (torsion1147 _)

include hb hl hf hw hT in
theorem average1148 (z : Option ν₀ → ℂ)
    (hz : ∀ o, ‖z o‖ = exp (o.elim (-M) (fun j =>
      change1076 (W v) (radius (v.embedding.comp ι)) j - b*fee1076 (payment1128 l α b) j)))
    (ha : ∀ a i j u, ‖v.embedding (r a i j u)‖ ≤ A) (P : Λ → ℝ)
    (hP : ∀ (k : V) a, (𝔼 j : Rot1148 N m, 𝔼 u, idealCost1131 N r n W v
      (fun j => phase1132 ω j (sign1147 (sign k))) z a j u) ≤ P a) :
    ∃ g : V × Rot1148 N m → X → ℝ, (∀ j u, 0 ≤ g j u + 0) ∧
      (𝔼 j, 𝔼 u, g j u) ≤ G (v.embedding.comp ι) + log (Nat.card T.gears.idx)/2 +
        ∑ a, ((b:ℝ) * (P a + ε) + overhead1122 (D a) n) ∧
      ∀ j u, (∑ᶠ k, ‖eval₂Hom v.embedding (fun o =>
        v.embedding (lift209 (turns1148 N n ω sign j) o) * z o)
        (actual1120 N T r n H hr ι b W R Z (c₀) v u k)‖^2) ≤ exp (2*g j u) := by
  have hu (i : J) : ‖z (some (aux1106 N i))‖ = exp (radius (v.embedding.comp ι) i) := by
    rw [hz]
    change exp (radius (v.embedding.comp ι) i - (b:ℝ)*0) = _
    rw [mul_zero,sub_zero]
  obtain ⟨g,hg,h⟩ := auxiliary1147 T v.embedding ι radius G sign hT
    (z ∘ some ∘ aux1106 N) hu
  refine mean1131 N T r n H hr ι b W R Z v l α hb hl hf (turns1148 N n ω sign)
    (valid1148 N n ω hw sign) _ z hz ha (fun j u => g j.1 u) _ P (fun j u => h j.1 u) ?_ ?_
  · rw [← univ_product_univ,expect_product]
    simp only [Fintype.expect_const]
    exact hg
  intro a
  rw [← univ_product_univ,expect_product]
  refine le_trans (expect_le_expect (fun k _ => hP k a)) ?_
  rw [Fintype.expect_const]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Rot1148
#print axioms Erdos366.Skeleton.Neutral.turns1148
#print axioms Erdos366.Skeleton.Neutral.valid1148
#print axioms Erdos366.Skeleton.Neutral.average1148
