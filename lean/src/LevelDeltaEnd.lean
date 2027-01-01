import LevelDeltaSum

/-! The auxiliary contribution summed over both directions. The
potential telescopes to J/2. The remaining term is the clipping cost. -/
namespace Global366.LevelClip
open Finset SlotEnergy.Component SlotEnergy.Component.Interlace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {n j L H : ℕ} {p q : Spec}

def potential (m h : ℕ) : ℝ :=
  (2*(m:ℝ)+1)*h^2 - 4*(h:ℝ)^3/3 + h/3

theorem potential_end (he : Even n) :
    potential (n/2) (n/2) - potential (n/2) 0 = Orders.J n / 2 := by
  obtain ⟨r,rfl⟩ := he
  rw [show (r+r)/2 = r by omega]
  unfold potential Orders.J
  push_cast
  ring

theorem auxRound_pair (he : Even n) (hp : p.b = p.a) (hq : q.b = q.a)
    (le : L ≤ H) (hh : H ≤ n/2) :
    auxRound p q n L H + auxRound q p n L H =
      -(potential (n/2) H - potential (n/2) L + cost 1 1 (n/2) L H)*p.a*q.a := by
  rw [auxRound_eq he hp hq (le.trans hh) hh,auxRound_eq he hq hp (le.trans hh) hh,
    cost_eq 1 1 le hh]
  unfold strip potential
  ring

theorem auxTotal_range (p q : Spec) (n j : ℕ) :
    auxTotal p q n j =
      ∑ t ∈ range j, auxRound p q n (Interlace.mesh n j t) (Interlace.mesh n j (t+1)) := by
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

theorem auxTotal_eq (he : Even n) (hp : p.b = p.a) (hq : q.b = q.a) (hj : 0 < j) :
    auxTotal p q n j + auxTotal q p n j =
      -(Orders.J n/2 + total 1 1 n j)*p.a*q.a := by
  rw [auxTotal_range,auxTotal_range,← sum_add_distrib]
  let V := fun t => potential (n/2) (Interlace.mesh n j t)
  calc
    _ = ∑ t ∈ range j, -(V (t+1) - V t +
        cost 1 1 (n/2) (Interlace.mesh n j t) (Interlace.mesh n j (t+1)))*p.a*q.a := by
      refine sum_congr rfl fun t ht => auxRound_pair he hp hq (mesh_mono n j (Nat.le_succ t)) ?_
      exact (mesh_mono n j (mem_range.mp ht : t+1 ≤ j)).trans_eq (mesh_end n j hj)
    _ = _ := by
      rw [← sum_mul,← sum_mul,sum_neg_distrib,sum_add_distrib,sum_range_sub V]
      unfold V
      rw [mesh_end n j hj,show Interlace.mesh n j 0 = 0 by simp [Interlace.mesh],potential_end he]
      rfl

end
end Global366.LevelClip
open Global366.LevelClip
#print axioms potential_end
#print axioms auxRound_pair
#print axioms auxTotal_range
#print axioms auxTotal_eq
