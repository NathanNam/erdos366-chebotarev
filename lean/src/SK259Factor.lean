import SK258Score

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


variable {K X J : Type} [Field K] {A : Env X}
  (P : WindowPrice.Mux K A J (Fin 2) 1)

/-- On a two-slot sensor, the terminal slot receives the whole
remaining geometric mass. After multiplying by the sensor weight,
the two slot masses are exactly m and q, respectively. -/
theorem factor259 (i : Fin 2) {q m : ℝ} (hq : 0 < q) (hm : 0 < m)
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

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.factor259
