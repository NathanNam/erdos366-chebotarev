import SK1129End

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
set_option maxHeartbeats 2400000
set_option maxRecDepth 65000
variable {Λ X F J : Type} [Field F] [Fintype Λ] {D : Λ → Type} [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (T : Trial F J X)
    (r : ∀ a, D a → Fin (N a+1) → X → F) (n : ℕ) (H : ℝ)
    (hr : ∀ a i k u, IsIntegral ℤ (r a i k u))


variable [Algebra ℚ F] (b : ℕ) (Y : ∀ a, X → D a → MvPolynomial (Option (Layout1106 D N J n)) F)
    (Z : ∀ a, Matrix (D a) (D a) (MvPolynomial (Layout1106 D N J n) F))



theorem unit1130 :
    ∃ k, ∀ u : X, array1118 N T r n H hr b Y Z u k = 1 := by
  obtain ⟨j,hj⟩ := T.gears_unit
  let e := pick1117 N T r n H hr
  refine ⟨e.symm (j,fun _ _ => 0),?_⟩
  intro u
  have h (a : Λ) : order1115 (fun _ : D a => (0 : Fin (n+1))) = 0 := by
    ext i
    rfl
  change MvPolynomial.rename some
      (MvPolynomial.rename (aux1106 (D:=D) (n:=n) N) (T.gears.coeff u j)) *
    (∏ a, block1115 (marker1117 (D:=D) (J:=J) N n a) b (Y a u) (Z a) (fun _ => 0)) = 1
  rw [hj,map_one,map_one,one_mul]
  refine Finset.prod_eq_one fun a _ => ?_
  rw [block1115,h,hermiteR_zero,mul_one]
  simp [mark1115]

open Real

theorem nonnegative1130 (σ : F →+* ℂ) (z : Option (Layout1106 D N J n) → ℂ)
    (u : X) (g : ℝ)
    (hg : (∑ᶠ k, ‖eval₂Hom σ z (array1118 N T r n H hr b Y Z u k)‖^2) ≤ exp (2*g)) :
    0 ≤ g := by
  obtain ⟨k,hk⟩ := unit1130 N T r n H hr b Y Z
  let := Fintype.ofFinite (joint1106 N T r n H hr).gears.idx
  rw [finsum_eq_sum_of_fintype] at hg
  have hs := (Finset.single_le_sum (f:=fun j => ‖eval₂Hom σ z
    (array1118 N T r n H hr b Y Z u j)‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)).trans hg
  rw [hk,map_one,norm_one,one_pow,one_le_exp_iff] at hs
  linarith

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unit1130
#print axioms Erdos366.Skeleton.Neutral.nonnegative1130
