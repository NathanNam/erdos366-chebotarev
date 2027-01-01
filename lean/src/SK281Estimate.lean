import SK281Limit
import SK281Factor
import SK281Pool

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


open PowerPrice Finset
open scoped BigOperators
variable {K X J I : Type} [Field K] [NumberField K] {A : Env X}
  [Fintype I] [Nonempty I] [Fintype X] [Nonempty X] (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
set_option maxHeartbeats 4800000

/-- Sum both slot corrections with their actual geometric weights. -/
theorem estimate281 {α κ q t m n y : ℝ} (hk : 0 < κ)
    (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y)
    (hw₀ : ∀ k, P.weight (0,k) = q+m) (hw₁ : ∀ k, P.weight (1,k) = t+n)
    (hr₀ : ∀ k, Sensor.ratio (P.base (0,k)) = q/(q+m))
    (hr₁ : ∀ k, Sensor.ratio (P.base (1,k)) = t/(t+n))
    (hE : (𝔼 k : I, 𝔼 φ : K →+* ℂ, 𝔼 x : X, ‖φ ((P.win (0,k)).x x : K)‖^2) + 1 ≤ y^2) :
    average281 P κ q t m n y - gain281 P α κ q t m n y +
      κ * ∑ i, P.weight i * lossRate α ≤
    κ * (Fintype.card I * (target259 q t m n y + terminal259 q t + (q+t+m+n)*Real.exp (-2*α)/2)) := by
  let h := q+t
  let H := h + (m+n)/(2*y)
  let W := H + m + n
  let A := W/(H+m)
  let B := W/(H+n)
  let d := H*W/((H+m)*(H+n))
  have hy' := zero_lt_one.trans_le hy
  have hh : 0 < h := add_pos hq ht
  have hH : 0 < H := add_pos hh (div_pos (add_pos hm hn) (by positivity))
  have hW : 0 < W := add_pos (add_pos hH hm) hn
  have hA : 0 < A := div_pos hW (add_pos hH hm)
  have hB : 0 < B := div_pos hW (add_pos hH hn)
  have hd : 0 < d := div_pos (mul_pos hH hW) (mul_pos (add_pos hH hm) (add_pos hH hn))
  let R := (Fintype.card I : ℝ)
  let A₀ := 𝔼 k : I, 𝔼 φ : K →+* ℂ, 𝔼 x : X, samplePrice280 P k q t m n y φ x
  let B₀ := change259 q m A d y α + change259 t n B d y α
  let C₀ := (q+m)*lossRate α + (t+n)*lossRate α
  have ha : average281 P κ q t m n y = κ * (R * A₀) := by
    rw [average281,expect_sum_comm]
    unfold R A₀
    rw [Fintype.card_mul_expect]
  have hg : gain281 P α κ q t m n y = R * (κ * B₀) := by
    rw [gain281,Fintype.sum_prod_type_right]
    have eq (k : I) : (∑ i : Fin 2, P.weight (i,k) *
        ∑ j : Fin 2, Sensor.prob (P.base (i,k)) j * β281 P α κ q t m n y (i,k) j) =
        κ * B₀ := pairGain281 P k hq ht hm hn (hw₀ k) (hw₁ k) (hr₀ k) (hr₁ k)
    simp_rw [eq]
    rw [sum_const,card_univ,nsmul_eq_mul]
  have hl : (∑ i, P.weight i * lossRate α) = R * C₀ := by
    rw [Fintype.sum_prod_type_right]
    simp only [Fin.sum_univ_two,hw₀,hw₁,sum_const,card_univ,nsmul_eq_mul]
    rfl
  rw [ha,hg,hl,← arithmetic259 hq ht hm hn hA hB hd hy' α]
  refine le_trans (b := κ * (R * (A₀ - B₀ + C₀))) (le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (sub_le_sub (pool281 P (q:=q) (t:=t) hm hn hy hE)
      le_rfl) le_rfl) (Nat.cast_nonneg _)) hk.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.estimate281
