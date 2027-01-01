import LevelArchEnd
import LevelFlow
import LevelDeltaEnd
import LevelDirect

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

variable [IsGalois ℚ K] (T : Slots K M)

theorem reflected_product (he : Even n) (hj : 0 < j)
    (φ : K →+* ℂ) (g : Aut K) (u v : Freq) :
    (∑ i, ((fixedBatch T n j).delivered i g u.val:ℝ) *
      (fixedBatch T n j).delivered i (partner φ g) v.val) -
    (∑ w, ((fixedBatch T n j).displaced w g u.val:ℝ) *
      (fixedBatch T n j).displaced w (partner φ g) v.val) =
    (n+1:ℝ) * ((traceSpec u).base n:ℝ) * (traceSpec v).base n -
      (Global366.Orders.J n/2 + LevelClip.total 1 1 n j) * (traceSpec u).a * (traceSpec v).a := by
  have e : rawFlow (traceSpec u) (traceSpec v) n j + rawFlow (traceSpec v) (traceSpec u) n j =
      -(Global366.Orders.J n/2 + LevelClip.total 1 1 n j) * (traceSpec u).a * (traceSpec v).a :=
    LevelClip.auxTotal_eq (p:=traceSpec u) (q:=traceSpec v) he rfl rfl hj
  rw [pair_from_rows T n hj φ g u v,e,neg_mul,neg_mul,sub_eq_add_neg]

theorem cost_exact (he : Even n) (hj : 0 < j) :
    (fixedBatch T n j).coreCost n = (Module.finrank ℚ K:ℝ)*LevelClip.scheduleCharge n j :=
  Arch.core _ he hj (direct_product T he hj) (reflected_product T he hj)

theorem cost_bound (he : Even n) (hn : 0 < n) (hj : 0 < j) :
    (fixedBatch T n j).coreCost n ≤ Batch.coreRate (Dsource/6) j n * cubic K n :=
  (cost_exact T he hj).trans_le (LevelClip.degree_scaled K he hn hj)

theorem unit_steps (he : Even n) (hj : 0 < j) (h : n/2 ≤ j) :
    (fixedBatch T n j).coreCost n = 0 := by
  rw [cost_exact T he hj,LevelClip.scheduleCharge_eq he hj,LevelClip.total_eq 1 1 n hj]
  have hs (i : ℕ) : LevelClip.step n j i = 0 ∨ LevelClip.step n j i = 1 := by
    have hu : Interlace.mesh n j i ≤ Interlace.mesh n j (i+1) := mesh_mono n j (Nat.le_succ i)
    have hn : n ≤ 2*j := by obtain ⟨r,rfl⟩ := he; omega
    have hm : Interlace.mesh n j (i+1) ≤ Interlace.mesh n j i + 1 := by
      unfold Interlace.mesh
      rw [Nat.mul_succ]
      exact (Nat.div_le_div_right (Nat.add_le_add_left hn (n*i))).trans
        (by rw [Nat.add_div_right _ (show 0 < 2*j by omega)])
    rcases (show Interlace.mesh n j (i+1) = Interlace.mesh n j i ∨
        Interlace.mesh n j (i+1) = Interlace.mesh n j i + 1 by omega) with ha | ha <;>
      simp [LevelClip.step,ha]
  rw [sum_eq_zero (fun i _ => by rcases hs i with hh | hh <;> simp [hh]),mul_zero,mul_zero]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms reflected_product
#print axioms cost_exact
#print axioms cost_bound
#print axioms unit_steps
