import SK521End
import SK466End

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


open scoped BigOperators
open PowerPrice Finset WindowPrice
variable {K X J I : Type} [Field K] {A : Env X} {N : ℕ}
  (P : Mux K A J (Fin 2 × I) N) (b : ℝ)
variable [Fintype I] [Fintype X] [Fintype J] [Nonempty X]

theorem combine527 {F : Type} [Field F] (τ : F →+* ℂ) (ι : K →+* F)
    (W : I → Frame442 F N) {m : ℕ}
    (g : I → cycle466 m N → P.Assign b → ℝ) (B : ℕ) (ε δ a : ℝ)
    (h : ∀ k x, (𝔼 i, 𝔼 l, 𝔼 p, g k (i,l,p) x) / 2 ≤
      (1+ε)*bound464 (sub521 P k) b τ ι (W k) (project521 P k b x) + δ) :
    letI := Fintype.ofFinite (P.Assign b)
    (𝔼 j, 𝔼 x, ((B:ℝ)*(∑ k, g k j x)/2 + a)) ≤
      (B:ℝ)*((1+ε)*(∑ k, mean468 (sub521 P k) τ ι (W k)) + Fintype.card I * δ) + a := by
  let := Fintype.ofFinite (P.Assign b)
  let u := fun x => (B:ℝ) * ((1+ε) *
    (∑ k, bound464 (sub521 P k) b τ ι (W k) (project521 P k b x)) + Fintype.card I * δ) + a
  have hu : (𝔼 x, u x) = (B:ℝ)*((1+ε)*(∑ k, mean468 (sub521 P k) τ ι (W k)) +
      Fintype.card I * δ) + a := by
    simp only [u,expect_add_distrib,Fintype.expect_const,← mul_expect,mean521]
  refine le_trans (commute466 (m:=m) (N:=N) (fun j x => (B:ℝ)*(∑ k, g k j x)/2 + a)
    u ?_) hu.le
  intro x
  unfold u
  simp only [expect_add_distrib,Fintype.expect_const,← expect_div,← mul_expect,expect_sum_comm]
  rw [mul_div_assoc,Finset.sum_div]
  have hs := Finset.sum_le_sum (s:=univ) (fun k _ => h k x)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hs
  exact add_le_add_left (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) a

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.combine527
