import SK851End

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


open Real Finset Matrix Erdos366.Register Erdos366.Chain Erdos366.Noise
variable {I X D : Type} [Fintype X] [Fintype D] [DecidableEq D]
set_option maxHeartbeats 6500000
set_option maxRecDepth 35000

theorem varied883 {R : Type} {y H B : R → ℝ} (hy : ∀ r, 0 < y r) (hb : ∀ r, 0 ≤ B r)
    (hH : ∀ r, B r ≤ 2*H r) (hr : ∀ r, 4*B r ≤ y r) :
    ∃ Z : R → ℝ, (∀ r, 0 < Z r) ∧ ∀ {C : Type} [Fintype C] [DecidableEq C] (τ : C → R) (k : C → ℕ),
      (∀ i, (k i : ℝ) ≤ B (τ i)) → ∀ (σ : (Σ i, Fin (k i+1)) ≃ D)
      (s : ∀ i, Spacing.Data (k i+1)) (a : ℝ), 0 < a →
      ∀ (e : D → I) (l g p q : D → ℝ), Function.Injective g →
      (∀ i j, l i < l j → p j < p i) → (∀ i j, g i < g j → q j < q i) →
      (∀ i j, p (σ ⟨i,j⟩) = a * (s i).p j) → (∀ i j, q (σ ⟨i,j⟩) = a * (s i).q j) →
      ∃ w : Link I D, w.e = e ∧ w.l = g ∧
        (∀ i, 0 < (w.L i i).re ∧ ((w.L i i).re : ℂ) = w.L i i) ∧
        (∀ i, 0 < (w.U i i).re ∧ ((w.U i i).re : ℂ) = w.U i i) ∧
        (∀ t j, w.L t j ≠ 0 → l j ≤ l t) ∧
        ∀ (f : C → X → ℂ) (x : X → D → ℂ),
        (∀ i j z, x z (σ ⟨i,j⟩) = (s i).x (f i z) j) →
        tax807 p q w + charge746 w x ≤ a * ∑ i, rate822 (s i) (y (τ i)) (H (τ i)) (Z (τ i)) (rmean (fun z => ‖f i z‖^2)) := by
  choose Z hz hprice using fun r => priced808 (I:=I) (X:=X) (hy r) (hb r) (hH r) (hr r)
  refine ⟨Z,hz,?_⟩
  intro C _ _ τ k hk σ s a ha e l g p q hi hl hg hp hq
  have hl' (i : C) (j t : Fin (k i+1)) (h : l (σ ⟨i,j⟩) < l (σ ⟨i,t⟩)) :
      (s i).p t < (s i).p j := by
    apply (mul_lt_mul_iff_right₀ ha).mp
    rw [← hp,← hp]
    exact hl _ _ h
  have hg' (i : C) (j t : Fin (k i+1)) (h : g (σ ⟨i,j⟩) < g (σ ⟨i,t⟩)) :
      (s i).q t < (s i).q j := by
    apply (mul_lt_mul_iff_right₀ ha).mp
    rw [← hq,← hq]
    exact hg _ _ h
  have hi' (i : C) : Function.Injective (fun j : Fin (k i+1) => g (σ ⟨i,j⟩)) := by
    intro j t h
    simpa using σ.injective (hi h)
  choose b he he' hL hU hlo hc using fun i =>
    hprice (τ i) (hk i) (s i) (div_pos ha (pow_pos (hz (τ i)) 2)) (fun j => e (σ ⟨i,j⟩))
      (fun j => l (σ ⟨i,j⟩)) (fun j => g (σ ⟨i,j⟩)) (hi' i) (hl' i) (hg' i)
  obtain ⟨w,we,wg,wL,wU,wl,hw⟩ := physical850 (X:=X) b σ e l g p q hi
    (fun i j => congrFun (he i) j) (fun i j => congrFun (he' i) j) hL hU hlo
  refine ⟨w,we,wg,wL,wU,wl,?_⟩
  intro f x hx
  rw [hw,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have eq : Z (τ i)^2 * (a / Z (τ i)^2) = a := by have h := hz (τ i); field_simp
  simp only [hp,hq,hx]
  simpa only [eq,rate822] using hc i (f i)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.varied883
