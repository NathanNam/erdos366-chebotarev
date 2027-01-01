import SK1130End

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
variable [Fintype X] [Nonempty X] {U : Type} [Fintype U] [Nonempty U]
    (χ : U → Layout1106 D N J n → F) (hc : ∀ j, phases209 (χ j)) (s : J → ℝ)
    (z : Option (Layout1106 D N J n) → ℂ)
    (hz : ∀ o, ‖z o‖ = exp (o.elim (-M) (fun j =>
      change1076 (W v) s j - b*fee1076 (payment1128 l α b) j)))
    (ha : ∀ a i j u, ‖v.embedding (r a i j u)‖ ≤ A)

def idealCost1131 (a : Λ) (j : U) (u : X) :=
  let q := rotate1128 v.embedding (χ j) z
  let st := ideal1126 (W v a) v.embedding (place1076 a) (r a) u q
  Q st.X st.W/2

include hb hl hf hc hz ha in
theorem mean1131 (g : U → X → ℝ) (G : ℝ) (P : Λ → ℝ)
    (hg : ∀ j u, (∑ᶠ k, ‖eval₂Hom v.embedding
      (rotate1128 v.embedding (χ j) z ∘ some ∘ aux1106 N) (T.gears.coeff u k)‖^2) ≤ exp (2*g j u))
    (hg₀ : (𝔼 j, 𝔼 u, g j u) ≤ G)
    (hP : ∀ a, (𝔼 j, 𝔼 u, idealCost1131 N r n W v χ z a j u) ≤ P a) :
    ∃ f : U → X → ℝ, (∀ j u, 0 ≤ f j u + 0) ∧
      (𝔼 j, 𝔼 u, f j u) ≤ G + ∑ a, ((b:ℝ) * (P a + ε) + overhead1122 (D a) n) ∧
      ∀ j u, (∑ᶠ k, ‖eval₂Hom v.embedding (fun o => v.embedding (lift209 (χ j) o) * z o)
        (actual1120 N T r n H hr ι b W R Z (c₀) v u k)‖^2) ≤ exp (2*f j u) := by
  let f := fun j u => g j u + budget1129 N r n b W v (rotate1128 v.embedding (χ j) z) u ε
  have h (j : U) (u : X) := joint1129 N T r n H hr ι b W R Z v l α hb hl hf s
    (hc j) z hz u (fun a i k => ha a i k u) (g j u) (hg j u)
  refine ⟨f,?_,?_,h⟩
  · intro j u
    rw [add_zero]
    exact nonnegative1130 N T r n H hr b _ _ v.embedding _ u _ (h j u)
  change (𝔼 j, 𝔼 u, (g j u + ∑ a, ((b:ℝ) * (idealCost1131 N r n W v χ z a j u + ε) +
    overhead1122 (D a) n))) ≤ _
  simp only [expect_add_distrib,Fintype.expect_const,expect_sum_comm,← mul_expect]
  refine add_le_add hg₀ (sum_le_sum fun a _ => ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hP a) le_rfl)
    (Nat.cast_nonneg b)) le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.idealCost1131
#print axioms Erdos366.Skeleton.Neutral.mean1131
