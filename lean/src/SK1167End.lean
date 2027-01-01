import SK1167Joint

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


open Gauss MvPolynomial Erdos366.Hermite Erdos366.Affine
open OAI.NumberTheory.ExtendedRiemannHypothesis
set_option maxHeartbeats 5400000
set_option maxRecDepth 88000
variable {Λ K : Type} [Field K] [NumberField K] {I D : Λ → Type} (N : Λ → ℕ)
    [Fintype Λ] [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)] [∀ a, Fintype (I a)]
    {U : Type} [Finite U] (W : U → ∀ a, Plan692 (I a) (D a) (N a))
    (freq : ∀ a, ℕ → D a → ℝ)

/-- The exact lower membership needed by trial1158, with the specified
finite box of perturbed readings. Only the plans enter the threshold.
The gate and original auxiliary legs are shared by the whole family. -/
theorem direct1167 (κ M C : ℝ) (hk : 0 ≤ κ) (hM : 0 ≤ M)
    (h₀ : ∀ v a, (W v a).l = freq a 0)
    (hl : ∀ v a (j : Fin (W v a).bs.length), ((W v a).bs.get j).l = freq a (j.val+1))
    (hp : ∀ a (j : Fin (N a+1)) i, 0 < freq a j.val i) :
    ∀ᶠ S : ℝ in atTop, ∀ t : Λ → ℝ, (∀ a, t a ≤ C*S) →
    ∀ (b n : ℕ), n+1 = b^2 →
    ∀ (F X J : Type) [Field F] [NumberField F] [Finite J]
      (ι : K →+* F) (S₀ : Gauss.System ι) (g : InfinitePlace F → U)
      (R : ∀ v a, Run692 K (W (g v) a) (v.embedding.comp ι))
      (Z : InfinitePlace F → ∀ a, Matrix (D a) (D a) (MvPolynomial (I a) K)),
    (∀ v a i j, constantCoeff (Z v a i j) = 0) →
    ∀ (T : Trial F J X) (r : ∀ a, D a → Fin (N a+1) → X → F)
      (c : InfinitePlace F → ∀ a, D a → Fin (N a+1) → X → F)
      (H : ℝ) (hr : ∀ a i k u, IsIntegral ℤ (r a i k u))
      (y pay : J → ℝ) (s : InfinitePlace F → J → ℝ)
      (l : ∀ a, ℕ → D a → ℝ) (α ε : ℝ), 0 ≤ ε →
    let fee := payment1128 (n:=n) l α b
    let w := fun v => state1075 (common1076 (N:=N) freq t S b ε y fee)
      (change1076 (P:=Mark1106 D n) (W (g v)) (s v) +
        (b:ℝ) • addFee1158 (D:=D) (N:=N) (n:=n) pay) κ b M
    let Y := actual1120 N T r n H hr ι b (W ∘ g) R Z c
    let B := fun v => perturbed1167 S₀ N T r (c v) n H b (W (g v)) (R v) (w v)
    ∀ v, (deform197 (joint1106 N T r n H hr) (Y v)).mapCoeff
        (S₀.arena.eval (w v)) ∈ (B v).lower := by
  filter_upwards [uniform1167 N freq κ M W C h₀ hl hp] with
    S hS t ht b n hn F X J iF nF fJ ι S₀ g R Z hZ T r c H hr y pay s l α ε he fee w Y B v
  have hf (p : Mark1106 D n) : 0 ≤ fee p := by
    unfold fee payment1128 fee1106 PowerPrice.pen
    positivity
  have h := joint1167 S₀ N T r (c v) n H hr b (W (g v)) (R v) (Z v)
    (fun _ => 0) freq t S ε κ M y (s v) pay fee hn (fun _ => map_zero _) (hZ v)
    hk hM he hf (hS t ht (g v))
  simp only [phi1167,map_zero,mul_zero,add_zero,one_pow,Finset.prod_const_one,one_mul] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.direct1167
