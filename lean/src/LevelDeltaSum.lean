import LevelDelta

namespace Global366.LevelClip
open Finset SlotEnergy.Component SlotEnergy.Component.Interlace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {n j m L H : ℕ} {p q : Spec}

theorem shift_sum (hm : H ≤ m) (a : ℝ) :
    (∑ i : Fin m, shift a (i.val+1) H) = a * strip m H := by
  rw [← strip_sum hm,mul_sum,← Fin.sum_univ_eq_sum_range]
  rfl

theorem clip_sum (he : Even n) (hp : p.b = p.a) (hl : L ≤ n/2) (hh : H ≤ n/2) :
    (∑ i : Fin (n+1), (p.clip n L H i:ℝ)) =
      (1+2*((n/2:ℕ):ℝ))*p.base n + p.a*(strip (n/2) H - strip (n/2) L) := by
  rw [split_list he]
  have h1 (i : Fin (n/2)) := clip_lower p he hp (x:=i.val+1) i.isLt L H
  have h2 (i : Fin (n/2)) := clip_upper p he hp (x:=i.val+1) i.isLt L H
  simp only [clip_lower p he hp (Nat.zero_le _), h1,h2,sum_add_distrib,sum_sub_distrib]
  rw [shift_sum hl,shift_sum hh]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,shift,zero_min,Nat.cast_zero]
  ring

def auxRound (p q : Spec) (n L H : ℕ) : ℝ :=
  ∑ i : Fin (n+1), (((p.clip n L H i:ℝ)-p.clip n L L i)*q.bottom n L +
    ((p.clip n H H i:ℝ)-p.clip n L H i)*q.ceiling n H)

def auxTotal (p q : Spec) (n j : ℕ) : ℝ :=
  ∑ t : Fin j, let L := Interlace.mesh n j t.val
               let H := Interlace.mesh n j (t.val+1)
               ∑ i : Fin (n+1), (((p.clip n L H i:ℝ)-p.clip n L L i)*q.bottom n L +
                  ((p.clip n H H i:ℝ)-p.clip n L H i)*q.ceiling n H)

theorem auxRound_eq (he : Even n) (hp : p.b = p.a) (hq : q.b = q.a)
    (hl : L ≤ n/2) (hh : H ≤ n/2) :
    auxRound p q n L H =
      -((strip (n/2) H - strip (n/2) L)*(L+(H:ℝ))) * p.a * q.a := by
  unfold auxRound
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, sum_sub_distrib,
    clip_sum he hp hl hh,clip_sum he hp hl hl,clip_sum he hp hh hh,
    (clip_guard q hl hq).1,(clip_guard q hh hq).2]
  ring

end
end Global366.LevelClip
open Global366.LevelClip
#print axioms shift_sum
#print axioms clip_sum
#print axioms auxRound_eq
