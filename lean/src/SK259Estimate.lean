import SK259Pool
import SK259Factor
import SK259Arithmetic
import SK258Limit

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
variable {K X J : Type} [Field K] [NumberField K] {A : Env X}
  [Fintype X] [Nonempty X] (P : WindowPrice.Mux K A J (Fin 2) 1)
set_option maxHeartbeats 4800000

/-- Sum both slot corrections with their actual geometric weights. -/
theorem estimate259 {α κ q t m n y : ℝ} (hk : 0 < κ)
    (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y)
    (hw₀ : P.weight 0 = q+m) (hw₁ : P.weight 1 = t+n)
    (hr₀ : Sensor.ratio (P.base 0) = q/(q+m)) (hr₁ : Sensor.ratio (P.base 1) = t/(t+n))
    (hE : (𝔼 φ : K →+* ℂ, 𝔼 x : X, ‖φ ((P.win 0).x x : K)‖^2) + 1 ≤ y^2) :
    average258 P κ q t m n y - gain258 P α κ q t m n y +
      κ * ∑ i, P.weight i * lossRate α ≤
    κ * (target259 q t m n y + terminal259 q t + (q+t+m+n)*Real.exp (-2*α)/2) := by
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
  have hg : gain258 P α κ q t m n y =
      κ * (change259 q m A d y α + change259 t n B d y α) := by
    let s := offset257 P α q t m n y
    rw [gain258,Fin.sum_univ_two,mul_add]
    change P.weight 0 * (∑ j : Fin 2, Sensor.prob (P.base 0) j * (κ*s 0 (j,none))) +
      P.weight 1 * (∑ j : Fin 2, Sensor.prob (P.base 1) j * (κ*s 1 (j,none))) = _
    rw [factor259 P 0 hq hm hw₀ hr₀ κ (fun j => s 0 (j,none)),
      factor259 P 1 ht hn hw₁ hr₁ κ (fun j => s 1 (j,none))]
    simp only [s,offset257,shift257,change259,hw₀,hw₁]
    norm_num
    rfl
  rw [hg,Fin.sum_univ_two,hw₀,hw₁,← arithmetic259 hq ht hm hn hA hB hd hy' α,
    average258,← mul_sub,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub
    (pool259 P (q:=q) (t:=t) hm hn hy hE) le_rfl) le_rfl) hk.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.estimate259
