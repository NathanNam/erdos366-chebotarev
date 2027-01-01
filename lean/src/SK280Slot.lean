import SK279End
import SK257End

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
open scoped Matrix.Norms.L2Operator BigOperators
variable {K X J I : Type} [Field K] {A : Env X}
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000

/-- The compensating shift can be chosen for every prescribed collection
of positive squared amplitudes, after the sensor scaling is fixed. -/
def compensate280 (C : Fin 2 × I → ℝ) (target : ∀ i, P.Term i → ℝ) (i : Fin 2 × I) (k : P.Term i) : ℝ :=
  target i k / Real.exp (-C i)^2

theorem amplitudes280 (r α M : ℝ) (C : Fin 2 × I → ℝ) (target : ∀ i, P.Term i → ℝ)
    (ht : ∀ i k, 0 < target i k) (z : Option ν[r] → ℂ)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M)
      (fun l => shiftVar244 P r (compensate280 P C target) l - r * sensorF210 P r α l))) :
    ∀ i k, ‖amp279 C z i k‖^2 = target i k := by
  have hp : ∀ i k, 0 < compensate280 P C target i k :=
    fun i k => div_pos (ht i k) (pow_pos (Real.exp_pos _) _)
  intro i k
  have h := (radii244 P r α M _ hp z hz).1 i k
  rw [amp279,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  unfold sig at h
  rw [h,compensate280,mul_div_cancel₀ _ (pow_pos (Real.exp_pos _) _).ne']

/-- The offset depends only on the sensor, the slot, and the chosen
amplitudes. It is independent of the common positive integer scale. -/
def shift280 (α u v a b : ℝ) (i : Fin 2 × I) (k : P.Term i) : ℝ :=
  Real.log ((if i.1 = 0 then (if k.1 = 0 then u else a) else (if k.1 = 0 then v else b)) /
    (P.weight i * Real.exp (-2*α))) / 2

/-- With the sensor scale and the Hermite scale equal, the explicit
offset realizes all four amplitudes, with no change to the markers. -/
theorem slot280 {D : ℕ} (hD : 0 < D) (α M : ℝ) {u v a b : ℝ}
    (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) :
    let r := (D:ℝ)
    let C := fun i => -(Real.log (r*(P.weight i * Real.exp (-2*α))/D))/2
    let s := PowerPrice.extend (P.Assign r) (shift280 P α u v a b) 0
    ∀ z : Option ν[r] → ℂ, (∀ o, ‖z o‖ = Real.exp (o.elim (-M)
      (fun l => s l - r * sensorF210 P r α l))) →
    ∀ j : I, (∀ k, ‖amp279 C z (0,j) (0,k)‖^2 = u) ∧ (∀ k, ‖amp279 C z (1,j) (0,k)‖^2 = v) ∧
    (∀ k, ‖amp279 C z (0,j) (1,some k)‖^2 = a) ∧
    (∀ k, ‖amp279 C z (1,j) (1,some k)‖^2 = b) := by
  intro r C s z hz
  have hc (i : Fin 2 × I) : Real.exp (-C i)^2 = P.weight i * Real.exp (-2*α) := by
    have hD' : (D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    unfold C r
    rw [mul_div_cancel_left₀ _ hD',neg_div,neg_neg,sq,← Real.exp_add,add_halves,
      Real.exp_log (mul_pos (P.weight_pos i) (Real.exp_pos _))]
  let t : ∀ i, P.Term i → ℝ := fun i k =>
    if i.1 = 0 then (if k.1 = 0 then u else a) else (if k.1 = 0 then v else b)
  have ht : ∀ i k, 0 < t i k := by
    intro i k
    unfold t
    split_ifs <;> assumption
  have hs : s = shiftVar244 P r (compensate280 P C t) := by
    funext o
    obtain ⟨i,k⟩ | ⟨i,k⟩ := o
    · change Real.log (t i k / (P.weight i * Real.exp (-2*α))) / 2 =
        Real.log (t i k / Real.exp (-C i)^2) / 2
      rw [hc]
    · rfl
  rw [hs] at hz
  have h := amplitudes280 P r α M C t ht z hz
  intro j
  refine ⟨fun k => ?_,fun k => ?_,fun k => ?_,fun k => ?_⟩
  · simpa [t] using h (0,j) (0,k)
  · simpa [t] using h (1,j) (0,k)
  · simpa [t] using h (0,j) (1,some k)
  · simpa [t] using h (1,j) (1,some k)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.compensate280
#print axioms Erdos366.Skeleton.Neutral.amplitudes280
#print axioms Erdos366.Skeleton.Neutral.shift280
#print axioms Erdos366.Skeleton.Neutral.slot280
