import SK1557Single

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


open Finset
open scoped BigOperators NumberField
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000

variable {K A Z X : Type} [Fintype K] [Fintype A] [Fintype Z] [Fintype X] {N : ℕ}

theorem mass1557 (e : X ≃ (K → A)) (v : K → A → ℂ) (s : K → A → ℝ)
    (D : K → ℝ) (F : ℝ) (hv : ∀ k, (∑ x, ‖v k x‖^2 * (s k x)^2) ≤ Real.exp (D k)^2) :
    (∑ x : X, ‖∏ k, v k (e x k)‖^2 * (Real.exp F * ∏ k, s k (e x k))^2)
      ≤ Real.exp (F + ∑ k, D k)^2 := by
  let f := fun k x => ‖v k x‖^2 * (s k x)^2
  have pos (k : K) : 0 ≤ ∑ x, f k x := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hh := Finset.prod_le_prod₀ (s:=Finset.univ) (fun k _ => pos k) (fun k _ => hv k)
  have eq : (∑ x : X, ‖∏ k, v k (e x k)‖^2 * (Real.exp F * ∏ k, s k (e x k))^2) =
      (Real.exp F)^2 * ∏ k, ∑ x, f k x := by
    rw [Fintype.prod_sum (κ:=fun _ : K => A) f,
      ← e.sum_comp (fun y => ∏ k, f k (y k)),mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [f,norm_prod,mul_pow,Finset.prod_pow,Finset.prod_mul_distrib]
    ring
  rw [eq,Real.exp_add,Real.exp_sum,mul_pow]
  exact mul_le_mul_of_nonneg_left (by simpa only [Finset.prod_pow] using hh) (sq_nonneg _)

omit [IsGalois ℚ E] in
theorem product1557 (M : K → Matrix (Fin N) A (𝓞 E)) (s : K → A → ℝ)
    (row : Z ≃ (K → Fin N)) (col : X ≃ (K → A)) (z : Z) (F : ℝ)
    (B : Z → X → 𝓞 E) (hB : ∀ y x, B y x = ∏ k, M k (row y k) (col x k))
    (σ : E →+* ℂ) :
    ∃ (c : Z → ℂ) (v : X → ℂ),
      (∀ y, c y ≠ 0 → row y < row z) ∧
      (∀ x, σ (B z x : E) = (∑ y, c y * σ (B y x : E)) + v x) ∧
      (∑ x, ‖v x‖^2 * (Real.exp F * ∏ k, s k (col x k))^2) ≤
        Real.exp (F + ∑ k, localDepth1557 (M k) (s k) (row z k) σ)^2 := by
  choose a u ha hu hi hv using fun k => single1557 (M k) (s k) (row z k) σ
  let v (x : X) := ∏ k, u k (col x k)
  let A₀ (y : Z) := ∏ k, a k (row y k)
  let c (y : Z) := (if z = y then (1:ℂ) else 0) - A₀ y
  refine ⟨c,v,?_,?_,mass1557 col u s _ F hv⟩
  · intro y h
    have ne : z ≠ y := by
      rintro rfl
      exact h (by simp only [c,A₀,ha,ite_true,Finset.prod_const_one,sub_self])
    have hm : A₀ y ≠ 0 := by
      intro he
      exact h (by simp only [c,ite_eq_right ne,he,sub_self])
    exact lt_of_le_of_ne (fun k => hu k _ fun h₀ =>
      hm (Finset.prod_eq_zero (Finset.mem_univ k) h₀)) (row.injective.ne ne.symm)
  intro x
  let ρ := σ.comp (algebraMap (𝓞 E) E)
  let f (k : K) (j : Fin N) := a k j * σ (M k j (col x k) : E)
  have main : v x = ∑ y, A₀ y * σ (B y x : E) := by
    have r (k : K) : u k (col x k) = ∑ j, f k j := (hi k _).symm
    unfold v
    simp_rw [r]
    rw [Fintype.prod_sum (κ:=fun _ : K => Fin N) f,
      ← row.sum_comp (fun w => ∏ k, f k (w k))]
    apply Finset.sum_congr rfl
    intro y _
    change (∏ k, a k (row y k) * ρ (M k (row y k) (col x k))) = A₀ y * ρ (B y x)
    rw [hB,map_prod,Finset.prod_mul_distrib]
  simp only [c,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,main,sub_add_cancel]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mass1557
#print axioms Erdos366.Skeleton.Neutral.product1557
