import SK1156End
import A57Input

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


open Matrix MvPolynomial Erdos366.Hermite Erdos366.Affine
set_option maxHeartbeats 1850000
set_option maxRecDepth 49000
variable {H D K F ν X : Type} [Fintype D] [DecidableEq D] [Fintype H]
    [Field K] [Field F] {N : ℕ} (W : Plan692 H D N) {φ : K →+* ℂ}
    (R : Run692 K W φ) (ι : K →+* F) (m : Edge1074 D N → ν)
    (a c : D → Fin (N+1) → X → F)
    {B : Type} [Field B] (L₀ : Subring B) (τ : F →+* B) (z : Option ν → B)

/-- The incoming head phase times the perturbed recursion, before the affine
change of rows. The same assignment supplies both lists and the last noise. -/
def input1167 (u : X) (i : D) : B :=
  z (some (m (align1074 W (W.e i)))) *
    Erdos366.Chain.output (τ.comp ι) (z ∘ some ∘ m ∘ align1074 W) (z none)
      (backward1057 (fun j : Fin N => fun k => τ (a k j.castSucc u)))
      (backward1057 (fun j : Fin N => fun k => τ (c k j.castSucc u)))
      (fun k => τ (a k (Fin.last N) u)) R.ps i

/-- Spectral 4461–4464 and 4475–4482 at the evaluated variables.
These coefficients are chosen simultaneously for all assignments. -/
theorem ray1167 (h : Erdos366.Affine.Basis L₀ τ (z ∘ some ∘ m ∘ align1074 W) (z none) W.e W.l) :
    ∃ (T : Matrix D D B) (r : D → B), (∀ i j, T i j ∈ L₀) ∧ (∀ i, r i ∈ L₀) ∧
      ∀ u i, eval₂Hom τ z (ray1113 W R ι m a c u i) =
        input1167 W R ι m a c τ z u i +
        (∑ k, T i k * input1167 W R ι m a c τ z u k) + r i := by
  let y := z ∘ some ∘ m ∘ align1074 W
  refine ⟨adjust ι τ y (z none) W.e R.B, bias ι τ y (z none) R.r,
    adjust_mem ι τ y (z none) W.e R.B h R.ho, fun i =>
    gated ι τ y (z none) W.e h (R.r i) (R.hr i), ?_⟩
  intro u i
  let q := Erdos366.Chain.output (τ.comp ι) y (z none)
    (backward1057 (fun j : Fin N => fun k => τ (a k j.castSucc u)))
    (backward1057 (fun j : Fin N => fun k => τ (c k j.castSucc u)))
    (fun k => τ (a k (Fin.last N) u)) R.ps
  refine (congrFun (atValue1114 W R ι m a c τ z u) i).trans ?_
  change y (W.e i) * (q i + (1-z none) *
    ∑ k, τ (ι (R.B i k)) * q k) + bias ι τ y (z none) R.r i =
      y (W.e i) * q i + (∑ k, adjust ι τ y (z none) W.e R.B i k * (y (W.e k) * q k)) +
        bias ι τ y (z none) R.r i
  rw [mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  have hn : y (W.e k) ≠ 0 := h.nz _
  unfold adjust
  field_simp [hn]

omit [Fintype H] in
theorem twist1167 (h : Erdos366.Affine.Basis L₀ τ (z ∘ some ∘ m ∘ align1074 W) (z none) W.e W.l)
    (Z : Matrix D D (MvPolynomial H K)) (hZ : ∀ i j, constantCoeff (Z i j) = 0) (i j : D) :
    eval₂Hom τ z (twist250 (placed1119 W ι m Z) i j) ∈ L₀ := by
  change ((twist250 (placed1119 W ι m Z)).map (eval₂Hom τ z)) i j ∈ L₀
  rw [value1119]
  exact gated ι τ _ _ W.e h _ (hZ i j)

omit [Fintype H] in
theorem multiplier1167 (h : Erdos366.Affine.Basis L₀ τ (z ∘ some ∘ m ∘ align1074 W) (z none) W.e W.l)
    (P₀ : MvPolynomial H K) (hp : constantCoeff P₀ = 0) :
    1 + (1-z none) * eval₂ (τ.comp ι) (z ∘ some ∘ m ∘ align1074 W) P₀ ∈ L₀ :=
  L₀.add_mem L₀.one_mem (gated ι τ _ _ W.e h _ hp)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.input1167
#print axioms Erdos366.Skeleton.Neutral.ray1167
#print axioms Erdos366.Skeleton.Neutral.twist1167
#print axioms Erdos366.Skeleton.Neutral.multiplier1167
