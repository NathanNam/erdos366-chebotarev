import SK859End
import SK621End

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


open Finset Erdos366.Register Erdos366.Noise
open scoped BigOperators
set_option maxHeartbeats 5600000
set_option maxRecDepth 28500
variable {K B D X : Type} [Field K] [NumberField K] [Fintype X]

omit [NumberField K] in
theorem norm875 (φ : K →+* ℂ) (z : K) : ‖(InfinitePlace.mk φ).embedding z‖ = ‖φ z‖ := by
  change (InfinitePlace.mk (InfinitePlace.mk φ).embedding) z = (InfinitePlace.mk φ) z
  rw [InfinitePlace.mk_embedding]

theorem mean875 (f : X → K) (g : Gal(K/ℚ)) :
    (𝔼 φ : K →+* ℂ, rmean (fun x => ‖(InfinitePlace.mk φ).embedding (g (f x))‖^2)) =
    𝔼 φ : K →+* ℂ, 𝔼 x, ‖φ (f x)‖^2 := by
  have h (φ : K →+* ℂ) :
      rmean (fun x => ‖(InfinitePlace.mk φ).embedding (g (f x))‖^2) =
      𝔼 x, ‖φ (g (f x))‖^2 := by
    simp only [norm875,rmean,expect_eq_sum_div_card,card_univ,div_eq_inv_mul]
  simp only [h]
  conv_lhs => rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  exact Emb.expect_comp g.toRingHom (fun φ : K →+* ℂ => ‖φ (f x)‖^2)

variable [Fintype D] [Fintype B] [Nonempty X] (f : B → X → K)
    (g : D → Gal(K/ℚ)) (I : D → Band) (κ : ℝ)

theorem total875 :
    mass843 (fun z : B × D => I z.2) κ +
      (𝔼 φ : K →+* ℂ, moment859 (fun z : B × D => I z.2) κ
        (fun x z => (InfinitePlace.mk φ).embedding (g z.2 (f z.1 x)))) =
    mass843 I κ * ∑ b, 𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ (f b x)‖^2+1) := by
  simp only [moment859,mass843,expect_sum_comm,← mul_expect,mean875,
    expect_add_distrib,Fintype.expect_const,Fintype.sum_prod_type]
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.norm875
#print axioms Erdos366.Skeleton.Neutral.mean875
#print axioms Erdos366.Skeleton.Neutral.total875
