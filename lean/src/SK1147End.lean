import SK1146End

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


open Finset Real MvPolynomial Gauss
open scoped BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 62000
variable {X J F K V : Type} [Field F] [Field K] [Fintype V]
    (T : Trial F J X) (τ : F →+* ℂ)

def sign1147 (s : J → Bool) (j : J) : F := if s j then -1 else 1

theorem torsion1147 (s : J → Bool) : phases209 (sign1147 (F:=F) s) := by
  intro j
  refine ⟨2,by decide,?_⟩
  simp [sign1147,apply_ite (fun x : F => x^2)]

theorem sum1147 (z : J → ℂ) (u : X) (g : ℝ)
    (hg : ∀ k, ‖eval₂Hom τ z (T.gears.coeff u k)‖ ≤ exp g) :
    (∑ᶠ k, ‖eval₂Hom τ z (T.gears.coeff u k)‖^2) ≤
      exp (2*(g + log (Nat.card T.gears.idx)/2)) := by
  let := Fintype.ofFinite T.gears.idx
  have : Nonempty T.gears.idx := ⟨T.gears_unit.choose⟩
  have hp : 0 < (Nat.card T.gears.idx:ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [finsum_eq_sum_of_fintype]
  refine (sum_le_sum (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hg k) 2)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,mul_add,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_add,exp_log hp,two_mul,exp_add]
  ring

variable [Fintype X] [Nonempty X] [Nonempty V] (ι : K →+* F)
    (radius : (K →+* ℂ) → J → ℝ) (G : (K →+* ℂ) → ℝ) (s : V → J → Bool)

theorem auxiliary1147 (h : T.Arch ι radius G s) (z : J → ℂ)
    (hz : ∀ j, ‖z j‖ = exp (radius (τ.comp ι) j)) :
    ∃ g : V → X → ℝ, (𝔼 j, 𝔼 u, g j u) ≤ G (τ.comp ι) + log (Nat.card T.gears.idx)/2 ∧
    ∀ j u, (∑ᶠ k, ‖eval₂Hom τ (fun i => τ (sign1147 (s j) i) * z i)
      (T.gears.coeff u k)‖^2) ≤ exp (2*g j u) := by
  obtain ⟨v,hv,hm⟩ := h τ z hz
  refine ⟨fun j u => v j u + log (Nat.card T.gears.idx)/2,?_,?_⟩
  · simp only [expect_add_distrib,Fintype.expect_const]
    exact add_le_add hm le_rfl
  intro j u
  apply sum1147
  intro k
  have he : (fun i => τ (sign1147 (s j) i) * z i) =
      fun i => if s j i then -z i else z i := by
    funext i
    unfold sign1147
    split <;> simp
  rw [he]
  change ‖eval₂Hom τ _ (∏ t, T.coeff t (k t) u)‖ ≤ _
  rw [map_prod,norm_prod]
  exact hv j u k

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sign1147
#print axioms Erdos366.Skeleton.Neutral.torsion1147
#print axioms Erdos366.Skeleton.Neutral.sum1147
#print axioms Erdos366.Skeleton.Neutral.auxiliary1147
