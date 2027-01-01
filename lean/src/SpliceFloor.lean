import SpliceCorner

/-! For this exact family of matrices one entry already forces
exponential growth of the squared Hilbert-Schmidt norm. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open Interlace GainLink.Packet
set_option maxHeartbeats 5000000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Finset GainLink NumberField

namespace Net
variable {A : Net K Z n}

theorem norm_floor (h : A.Corner) (r : InfinitePlace K → A.S → ℝ)
    (τ : K →ₐ[ℚ] ℂ) :
    (2 / Real.sqrt 3)^n ≤ Inputs.idealHS2
      (fun ρ i j => rescale A.X ρ (r (InfinitePlace.mk ρ.toRingHom)) i j) τ := by
  let Y := rescale A.X τ (r (InfinitePlace.mk τ.toRingHom))
  let f := fun i j => ‖Inputs.idealRow (fun l => Y i l) j‖^2 / coordWeight j
  let j : Coord n A.S := .inl (Fin.last n)
  have hn (a b) : 0 ≤ f a b := div_nonneg (sq_nonneg _) (coordWeight_pos b).le
  have hu : f j j = (2 / Real.sqrt 3)^n := by
    unfold f Y
    rw [show Inputs.idealRow (fun l => rescale A.X τ (r (InfinitePlace.mk τ.toRingHom)) j l) j =
          (hexScale:ℂ)^n from pure_row h τ _,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg hexScale_pos.le,← pow_mul,mul_comm n 2,pow_mul,hexScale_sq]
    simp [coordWeight,j]
  rw [← hu]
  exact (Finset.single_le_sum (fun b _ => hn j b) (mem_univ j)).trans
    (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hn a b)) (mem_univ j))

theorem floor_base : (1:ℝ) < 2 / Real.sqrt 3 := by
  rw [lt_div_iff₀ (by positivity : 0 < Real.sqrt 3),one_mul]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

end Net
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Net.norm_floor
#print axioms Net.floor_base
