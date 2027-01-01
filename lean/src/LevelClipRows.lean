import LevelClipMesh

/-! Specialize the actual interlacing lists to the two indices at
distance x from the middle. -/
namespace Global366.LevelClip
open SlotEnergy.Component.Interlace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def upIndex (n x : ℕ) (hx : x ≤ n/2) : Fin (n+1) := ⟨n/2+x,by omega⟩
def downIndex (n x : ℕ) : Fin (n+1) := ⟨n/2-x,by omega⟩

variable (p : Spec) {n x : ℕ} (he : Even n) (eq : p.b = p.a)
include he in
theorem center : Orders.offset n p.a p.t + p.a*(n/2) = p.base n := by
  have hn : 2*(n/2) = n := by obtain ⟨m,hm⟩ := he; omega
  unfold Orders.offset Spec.base
  rw [mul_comm p.a,← Nat.mul_add,Nat.sub_add_cancel (p.ha.trans p.hb),
      ← mul_assoc,mul_comm (n/2) 2,hn]

include he eq in
theorem clip_upper (hx : x ≤ n/2) (l h : ℕ) :
    (p.clip n l h (upIndex n x hx) : ℝ) = p.base n + shift p.a x h := by
  have hi : p.goal n (upIndex n x hx) = p.base n + p.a*x := by
    change Orders.offset n p.a p.t + p.a*(n/2+x) = _
    rw [Nat.mul_add,← add_assoc,center p he]
  have hh : p.clip n l h (upIndex n x hx) = p.base n + p.a*(min x h) := by
    rw [Spec.clip,hi,Spec.bottom,Spec.ceiling,eq,mul_min_of_nonneg _ _ (Nat.zero_le p.a)]
    omega
  rw [hh, Nat.cast_add, Nat.cast_mul, shift]

include he eq in
theorem clip_lower (hx : x ≤ n/2) (l h : ℕ) :
    (p.clip n l h (downIndex n x) : ℝ) = p.base n - shift p.a x l := by
  have hi : p.goal n (downIndex n x) + p.a*x = p.base n := by
    change Orders.offset n p.a p.t + p.a*(n/2-x) + p.a*x = _
    rw [add_assoc,← Nat.mul_add,Nat.sub_add_cancel hx,center p he]
  have hh : p.clip n l h (downIndex n x) + p.a*(min x l) = p.base n := by
    rw [Spec.clip,Spec.bottom,Spec.ceiling,eq,mul_min_of_nonneg _ _ (Nat.zero_le p.a)]
    omega
  rw [eq_sub_iff_add_eq,shift,← Nat.cast_mul,← Nat.cast_add,hh]

theorem clip_guard (hh : x ≤ n/2) (eq' : p.b = p.a) :
    (p.bottom n x:ℝ) = p.base n - (p.a:ℝ)*x ∧
    (p.ceiling n x:ℝ) = p.base n + (p.a:ℝ)*x := by
  rw [Spec.bottom,Spec.ceiling,Nat.cast_sub (p.nonnegative n x hh),eq']
  push_cast
  exact ⟨rfl,rfl⟩

end
end Global366.LevelClip
open Global366.LevelClip
#print axioms center
#print axioms clip_upper
#print axioms clip_lower
#print axioms clip_guard
