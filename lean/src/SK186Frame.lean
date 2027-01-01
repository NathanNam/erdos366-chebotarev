import SK186Err
import SK186Round
import SK186Budget

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8400

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open InnerProductSpace

theorem frame186 (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} {J : Type} [Fintype J] (B : Type) [Fintype B]
      (M : Matrix (Fin m) J (𝓞 K)) (s : J → ℝ) (_e : Fin m ≃ J)
      (q : Fin m → ℕ) (Z H Q : ℝ),
      2 ≤ Z → C ≤ Z → Z ≤ H → H ≤ Q →
      Z^3 ≤ H → Z^(power186 m (Fintype.card (K →ₐ[ℚ] ℂ))) ≤ H →
      (m:ℝ) ≤ Z → (Fintype.card (J ⊕ B):ℝ) ≤ Z →
      (Fintype.card (Equiv.Perm (Fin m)):ℝ) ≤ Z →
      Function.Bijective M.mulVec → boundedEntries M Z →
      (∀ j, |s j| ≤ Z ∧ 1 ≤ |s j| * Z) → (∀ i, (q i:ℝ) ≤ 2*Q) →
      ∃ R : Matrix (Fin m) (Fin m) (𝓞 K),
      (∀ i j, i < j → R i j = 0) ∧ (∀ i, R i i = (q i : 𝓞 K)) ∧
      boundedEntries R (Q^5) ∧
      (∀ σ i, 1 ≤ H*‖gramSchmidt ℂ (arr186 M s σ) i‖) ∧
      ∀ U : Matrix (Fin m) B (𝓞 K), boundedEntries U H → ∀ σ i,
        ‖arr186 (appendCols (R*M) U) (Sum.elim s (fun _ => 1)) σ i -
          idealRow186 B (arr186 M s σ) q i‖ ≤ H^4 := by
  obtain ⟨C,hC,hr⟩ := round186 K
  refine ⟨C,hC,?_⟩
  intro m J _ B _ M s e q Z H Q hz hcz hzh hhq h₁ h₂ hm hcard hperm hb hw hs hq
  have hp : 1 ≤ Z := by linarith
  have hJ : (Fintype.card J:ℝ) ≤ Z := by
    rw [← Fintype.card_congr e,Fintype.card_fin]
    exact hm
  have ha (σ : K →ₐ[ℚ] ℂ) (c : Fin m → ℂ) (i : Fin m) :
      ‖c i‖ ≤ H * ‖∑ j, c j • arr186 M s σ j‖ :=
    (readBound186 M s e hb hp hperm hw (fun j => (hs j).2) σ c i).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  have hr₀ (σ : K →ₐ[ℚ] ℂ) (j) : ‖arr186 M s σ j‖ ≤ H :=
    (readings186 M s hp hJ hw (fun j => (hs j).1) σ j).trans h₁
  obtain ⟨R,c,ht,hd,hc,he,hbnd⟩ :=
    hr (arr186 M s) (fun σ => independent186 _ (ha σ)) (conjArr186 M s) q
  have hc' (σ i j) : ‖c σ i j‖ ≤ H * ‖gramSchmidt ℂ (arr186 M s σ) i‖ := by
    rw [← he]
    exact ha σ (c σ i) j
  refine ⟨R,ht,hd,?_,?_,?_⟩
  · intro i j σ
    have hH : 2 ≤ H := hz.trans hzh
    refine roundBound186 hH hhq (y := c σ i j) ?_ (Nat.cast_nonneg _) (hq i) ?_
    · rw [Complex.ofReal_natCast]
      exact (hbnd σ i j).trans (hcz.trans hzh)
    exact (hc' σ i j).trans (mul_le_mul_of_nonneg_left
      ((shortResidual186 _ i).trans (hr₀ σ i)) (by linarith))
  · intro σ i
    simpa only [hc σ i i le_rfl,ite_true,norm_one] using hc' σ i i
  · intro U hU σ i
    exact roundError186 M s R U σ q i (c σ i) (he σ i) (hp.trans hzh)
      (hm.trans hzh) (hcard.trans hzh) hU (hr₀ σ) fun j => (hbnd σ i j).trans (hcz.trans hzh)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.frame186
