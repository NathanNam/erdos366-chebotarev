import SK286Raw
import SK286Center
import SK285End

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
variable {K X J I : Type} [Field K] {A : Env X}
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
set_option maxHeartbeats 10000000
theorem offGain286 (k : I) {α κ q t m n y : ℝ}
    (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n)
    (hw₀ : P.weight (0,k) = q+m) (hw₁ : P.weight (1,k) = t+n)
    (hr₀ : Sensor.ratio (P.base (0,k)) = q/(q+m))
    (hr₁ : Sensor.ratio (P.base (1,k)) = t/(t+n)) :
    (∑ i : Fin 2, P.weight (i,k) * ∑ j : Fin 2, Sensor.prob (P.base (i,k)) j *
      (κ * shift280 P α (m/y^2) (n/y^2) q t (i,k) (j,none))) =
      κ * (change259 q m 1 1 y α + change259 t n 1 1 y α) := by
  let s := shift280 P α (m/y^2) (n/y^2) q t
  rw [Fin.sum_univ_two,mul_add]
  rw [factor281 P (0,k) hq hm hw₀ hr₀ κ (fun j => s (0,k) (j,none)),
    factor281 P (1,k) ht hn hw₁ hr₁ κ (fun j => s (1,k) (j,none))]
  simp only [s,shift280,change259,hw₀,hw₁]
  norm_num

variable (pairedAt : (K →+* ℂ) → Prop)

def pairBill286 (α κ q t m n y : ℝ) (k : I) (φ : K →+* ℂ) : ℝ :=
  ∑ b : Fin 2, P.weight (b,k) * ∑ j : Fin 2, Sensor.prob (P.base (b,k)) j *
    β285 P pairedAt α κ q t m n y φ (b,k) j

/-- Keep a separate signed square excess for each label, even in the
paired case. This avoids any restricted average over the paired places. -/
theorem sample286 (k : I) (φ : K →+* ℂ) (x : X)
    {α κ q t m n y : ℝ} (hk : 0 < κ)
    (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y)
    (hw₀ : P.weight (0,k) = q+m) (hw₁ : P.weight (1,k) = t+n)
    (hr₀ : Sensor.ratio (P.base (0,k)) = q/(q+m))
    (hr₁ : Sensor.ratio (P.base (1,k)) = t/(t+n))
    (hc : pairedAt φ → φ ((P.win (1,k)).x x : K) = star (φ ((P.win (0,k)).x x : K))) :
    κ * sample285 P pairedAt k q t m n y φ x - pairBill286 P pairedAt α κ q t m n y k φ +
      κ * ((q+m)*lossRate α+(t+n)*lossRate α) ≤
    κ * (target286 (pairedAt φ) q t m n y + terminal259 q t +
      (q+t+m+n)*Real.exp (-2*α)/2 +
      err286 y m (φ ((P.win (0,k)).x x : K)) + err286 y n (φ ((P.win (1,k)).x x : K))) := by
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
  by_cases hp : pairedAt φ
  · simp only [pairBill286,β285,offset284,sample285,target286,ite_eq_left hp]
    rw [pairGain281 P k hq ht hm hn hw₀ hw₁ hr₀ hr₁,
      ← arithmetic259 hq ht hm hn hA hB hd hy' α]
    simp only [samplePrice280,err286,hc hp,norm_star]
    dsimp only [d,A,B,W,H,h]
    exact le_of_eq (by ring)
  · simp only [pairBill286,β285,offset284,sample285,target286,ite_eq_right hp]
    rw [offGain286 P k hq ht hm hn hw₀ hw₁ hr₀ hr₁]
    have he := arithmetic259 hq ht hm hn one_pos one_pos one_pos hy' α
    simp only [Real.log_one,mul_zero,add_zero,zero_div] at he
    have hpos : 0 < jointConstant := lt_trans (by norm_num) constantLower241
    have hx := Real.log_nonneg (show 1 ≤ 1+jointConstant/y by
      exact le_add_of_nonneg_right (by positivity))
    have hex : 0 ≤ (m+n)/2 * Real.log (1+jointConstant/y) :=
      mul_nonneg (by positivity) hx
    simp only [offSample284,err286]
    linear_combination κ * he + κ * hex

variable [Fintype X] [Nonempty X] [Fintype I] [Nonempty I] [NumberField K]

theorem estimate286 {α κ q t m n y : ℝ} (hk : 0 < κ)
    (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y)
    (hw₀ : ∀ k, P.weight (0,k) = q+m) (hw₁ : ∀ k, P.weight (1,k) = t+n)
    (hr₀ : ∀ k, Sensor.ratio (P.base (0,k)) = q/(q+m))
    (hr₁ : ∀ k, Sensor.ratio (P.base (1,k)) = t/(t+n))
    (hc : ∀ φ : K →+* ℂ, pairedAt φ → ∀ (k : I) z,
      φ ((P.win (1,k)).x z : K) = star (φ ((P.win (0,k)).x z : K)))
    (hA : (𝔼 k : I, 𝔼 φ : K →+* ℂ, 𝔼 x : X, ‖φ ((P.win (0,k)).x x : K)‖^2) + 1 ≤ y^2)
    (hB : (𝔼 k : I, 𝔼 φ : K →+* ℂ, 𝔼 x : X, ‖φ ((P.win (1,k)).x x : K)‖^2) + 1 ≤ y^2) :
    net285 P pairedAt α κ q t m n y + κ * ∑ i, P.weight i * lossRate α ≤
    κ * (Fintype.card I * ((𝔼 φ, (target286 (pairedAt φ) q t m n y + terminal259 q t)) +
      (q+t+m+n)*Real.exp (-2*α)/2)) := by
  have h := assemble286
    (fun k (φ : K →+* ℂ) x => φ ((P.win (0,k)).x x : K))
    (fun k (φ : K →+* ℂ) x => φ ((P.win (1,k)).x x : K))
    (fun k φ x => sample285 P pairedAt k q t m n y φ x)
    (pairBill286 P pairedAt α κ q t m n y)
    (fun φ => target286 (pairedAt φ) q t m n y + terminal259 q t +
      (q+t+m+n)*Real.exp (-2*α)/2)
    ((q+m)*lossRate α+(t+n)*lossRate α)
    hk hm hn hy hA hB (fun k φ x => sample286 P pairedAt k φ x hk hq ht hm hn hy
      (hw₀ k) (hw₁ k) (hr₀ k) (hr₁ k) (fun hφ => hc φ hφ k x))
  have hl : (∑ i, P.weight i * lossRate α) =
      (Fintype.card I:ℝ) * ((q+m)*lossRate α+(t+n)*lossRate α) := by
    rw [Fintype.sum_prod_type_right]
    simp only [Fin.sum_univ_two,hw₀,hw₁,sum_const,card_univ,nsmul_eq_mul]
  rw [hl]
  simp only [net285,average285,gain285,Fintype.sum_prod_type_right]
  simpa only [pairBill286,expect_add_distrib,Fintype.expect_const] using h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.offGain286
#print axioms Erdos366.Skeleton.Neutral.pairBill286
#print axioms Erdos366.Skeleton.Neutral.sample286
#print axioms Erdos366.Skeleton.Neutral.estimate286
