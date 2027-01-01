import SK1643Limit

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


open WindowPrice
open scoped BigOperators NumberField
set_option maxHeartbeats 790000
set_option maxRecDepth 10500
omit [IsGalois ℚ E]

variable (sys : WindowPrice.System E) (v : FinPlace E)

theorem limitAffine1643 {f : TestPrice E → ℝ} (hf : TestPrice.Aff f) :
    Tendsto (fun κ : ℝ => f (sys.W v κ)) (𝓝[>] 0) (𝓝 (f sys.C)) := by
  induction hf with
  | const c => exact tendsto_const_nhds
  | cost t => exact thermal1643 sys v t
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | const_mul c _ ih => exact ih.const_mul c

theorem affine1643 {f g : TestPrice E → ℝ} (hf : TestPrice.Aff f) (hg : TestPrice.Aff g)
    (h : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ Z : ScaledModel v κ, f Z.testPrice ≤ g Z.testPrice) :
    f sys.C ≤ g sys.C := by
  apply le_of_tendsto_of_tendsto (limitAffine1643 sys v hf) (limitAffine1643 sys v hg)
  filter_upwards [self_mem_nhdsWithin,h] with κ hk hκ
  exact (sys.W_transfer v hk).le hf hg hκ

variable {I : Type} [Fintype I] {X Y : I → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
    (Q : ∀ i, Test E (A i)) (P₀ : ∀ i, Test E (B i)) (w : I → ℝ) {b : ℝ}

theorem weighted1643
    (h : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ Z : ScaledModel v κ,
      (∑ i, w i * (Z.testPrice.cost (Q i) - Z.testPrice.cost (P₀ i))) ≤ b) :
    (∑ i, w i * (sys.C.cost (Q i) - sys.C.cost (P₀ i))) ≤ b := by
  have lim : Tendsto (fun κ : ℝ =>
      ∑ i, w i * ((sys.W v κ).cost (Q i) - (sys.W v κ).cost (P₀ i)))
      (𝓝[>] 0) (𝓝 (∑ i, w i * (sys.C.cost (Q i) - sys.C.cost (P₀ i)))) :=
    tendsto_finsetSum _ fun i _ =>
      ((thermal1643 sys v (Q i)).sub (thermal1643 sys v (P₀ i))).const_mul (w i)
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,h] with κ hk hκ
  transfer_price sys.W_transfer v hk
  exact hκ

theorem transfer1643
    (h : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ Z : ScaledModel v κ,
      (∑ i, w i • (((Q i).read Z).cost - ((P₀ i).read Z).cost)) ≤ Asymptotic.const Z.U b) :
    (∑ i, w i * (sys.C.cost (Q i) - sys.C.cost (P₀ i))) ≤ b := by
  refine weighted1643 sys v Q P₀ w ?_
  filter_upwards [h] with κ hκ Z
  rw [← Asymptotic.const_le (u := Z.U),map_sum]
  have eq (i : I) : Asymptotic.const Z.U
      (w i * (Z.testPrice.cost (Q i) - Z.testPrice.cost (P₀ i))) =
      w i • (((Q i).read Z).cost - ((P₀ i).read Z).cost) := by
    rw [← smul_eq_mul,map_smul,map_sub,Z.const_testPrice,Z.const_testPrice]
  simp_rw [eq]
  exact hκ Z

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.limitAffine1643
#print axioms Erdos366.Skeleton.Neutral.affine1643
#print axioms Erdos366.Skeleton.Neutral.weighted1643
#print axioms Erdos366.Skeleton.Neutral.transfer1643
