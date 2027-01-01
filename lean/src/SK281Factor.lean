import SK259Estimate
import SK280Cost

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


variable {K X J I : Type} [Field K] {A : Env X}
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)

/-- After multiplication by weight, the two geometric probabilities
of any one sensor are its two prescribed slot masses. -/
theorem factor281 (i : Fin 2 × I) {q m : ℝ} (hq : 0 < q) (hm : 0 < m)
    (hw : P.weight i = q+m) (hr : Sensor.ratio (P.base i) = q/(q+m))
    (κ : ℝ) (s : Fin 2 → ℝ) :
    P.weight i * (∑ j : Fin 2, Sensor.prob (P.base i) j * (κ * s j)) =
      κ * (m * s 0 + q * s 1) := by
  have ht : Sensor.prob (P.base i) (1 : Fin 2) = Sensor.ratio (P.base i) := by
    rw [Sensor.prob,ite_eq_left (show (1 : Fin 2) = Fin.last 1 from rfl),mul_one]
    exact pow_one _
  have hp := add_pos hq hm
  rw [Fin.sum_univ_two,Sensor.prob_zero (N := 0),ht,hw,hr]
  field_simp
  ring

/-- The actual joint offsets give the two logarithmic changes at
each paired index. There is no dependence on the other pairs. -/
theorem pairGain281 (k : I) {α κ q t m n y : ℝ}
    (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n)
    (hw₀ : P.weight (0,k) = q+m) (hw₁ : P.weight (1,k) = t+n)
    (hr₀ : Sensor.ratio (P.base (0,k)) = q/(q+m))
    (hr₁ : Sensor.ratio (P.base (1,k)) = t/(t+n)) :
    let h := q+t
    let H := h + (m+n)/(2*y)
    let W := H + m + n
    let A := W/(H+m)
    let B := W/(H+n)
    let d := H*W/((H+m)*(H+n))
    (∑ i : Fin 2, P.weight (i,k) * ∑ j : Fin 2, Sensor.prob (P.base (i,k)) j *
      (κ * offset280 P α q t m n y (i,k) (j,none))) =
      κ * (change259 q m A d y α + change259 t n B d y α) := by
  intro h H W A B d
  let s := offset280 P α q t m n y
  rw [Fin.sum_univ_two,mul_add]
  rw [factor281 P (0,k) hq hm hw₀ hr₀ κ (fun j => s (0,k) (j,none)),
    factor281 P (1,k) ht hn hw₁ hr₁ κ (fun j => s (1,k) (j,none))]
  simp only [s,offset280,shift280,change259,hw₀,hw₁]
  norm_num
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.factor281
#print axioms Erdos366.Skeleton.Neutral.pairGain281
