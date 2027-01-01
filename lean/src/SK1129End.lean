import SK1124End
import SK1127End
import SK1128End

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

def budget1129 (q : Option ν₀ → ℂ) (u : X) (ε : ℝ) :=
  ∑ a, cost1127 (W v a) v.embedding (place1076 a) (r a) u q b n ε

include hb hl hf in
theorem joint1129 (s : J → ℝ) {χ : ν₀ → F} (hc : phases209 χ)
    (z : Option ν₀ → ℂ)
    (hz : ∀ o, ‖z o‖ = exp (o.elim (-M) (fun j =>
      change1076 (W v) s j - b*fee1076 (payment1128 l α b) j)))
    (u : X) (ha : ∀ a i j, ‖v.embedding (r a i j u)‖ ≤ A)
    (g : ℝ) :
    let q := rotate1128 v.embedding χ z
    (∑ᶠ k, ‖eval₂Hom v.embedding (q ∘ some ∘ aux1106 N) (T.gears.coeff u k)‖^2) ≤ exp (2*g) →
    (∑ᶠ k, ‖eval₂Hom v.embedding q
      (actual1120 N T r n H hr ι b W R Z (c₀) v u k)‖^2) ≤
      exp (2*(g + budget1129 N r n b W v q u ε)) := by
  intro q hg
  obtain ⟨ht,hd,hp,_⟩ := split1128 (W v) l α b s M v.embedding hc z hz
  unfold actual1120
  rw [squares1124,mul_add,exp_add,budget1129,Finset.mul_sum,exp_sum]
  refine mul_le_mul hg ?_ (Finset.prod_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (exp_pos _).le
  apply Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro a _
  have h := sector1127 (W v a) v.embedding ι (R v a) (place1076 a) (r a) u
    (Z v a) q (marker1117 N n a) b (l a) α hb (hl a) (hp a) (hf a) (ha a) (hd a) ht.le
  refine le_trans ?_ h
  apply le_of_eq
  congr 1
  ext i
  simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.budget1129
#print axioms Erdos366.Skeleton.Neutral.joint1129
