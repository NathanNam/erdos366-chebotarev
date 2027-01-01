import BlockPeak

/-! The two endpoints can advance at different times. Clipping with
the old lower and new upper endpoint is the intermediate list. -/
namespace Global366.SlotEnergy.Component.Interlace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

structure Spec where
  a : ℕ
  b : ℕ
  t : ℕ
  ha : a ≤ b
  hb : b ≤ 2*t

namespace Spec
variable (p : Spec) (n : ℕ)
def base := n*p.t
def bottom (l : ℕ) := p.base n - p.b*l
def ceiling (h : ℕ) := p.base n + p.b*h
def goal (i : Fin (n+1)) := Global366.Orders.order n p.a p.t i.val
def clip (l h : ℕ) (i : Fin (n+1)) :=
  max (p.bottom n l) (min (p.ceiling n h) (p.goal n i))

theorem inside (l h : ℕ) (i : Fin (n+1)) :
    p.bottom n l ≤ p.clip n l h i ∧ p.clip n l h i ≤ p.ceiling n h := by
  unfold clip bottom ceiling
  omega

theorem sorted (l h : ℕ) : Monotone (p.clip n l h) := by
  intro i j hij
  exact max_le_max (le_refl _) (min_le_min (le_refl _)
    (Nat.add_le_add_left (Nat.mul_le_mul_left p.a hij) _))

theorem start : p.clip n 0 0 = fun _ => p.base n := by
  funext i
  simp [clip,bottom,ceiling]

theorem up {l h : ℕ} (hl : l ≤ h) (i : Fin (n+1)) :
    p.clip n l l i ≤ p.clip n l h i := by
  exact max_le_max (le_refl _) (min_le_min
    (Nat.add_le_add_left (Nat.mul_le_mul_left p.b hl) _) (le_refl _))

theorem down {l h : ℕ} (hl : l ≤ h) (i : Fin (n+1)) :
    p.clip n h h i ≤ p.clip n l h i := by
  exact max_le_max (Nat.sub_le_sub_left (Nat.mul_le_mul_left p.b hl) _) (le_refl _)

theorem nonnegative (h : ℕ) (hh : h ≤ n/2) : p.b*h ≤ p.base n := by
  have h2 : 2*h ≤ n := by omega
  calc
    _ ≤ 2*p.t*h := Nat.mul_le_mul_right _ p.hb
    _ = (2*h)*p.t := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h2

theorem finish (he : Even n) : p.clip n (n/2) (n/2) = p.goal n := by
  have ht := p.ha.trans p.hb
  have ha := Nat.mul_le_mul_right (n/2) p.ha
  have hn : 2*(n/2) = n := by obtain ⟨m,hm⟩ := he; omega
  have hx : Global366.Orders.offset n p.a p.t + p.a*(n/2) = p.base n := by
    unfold Global366.Orders.offset base
    rw [mul_comm p.a,← Nat.mul_add,Nat.sub_add_cancel ht,
      ← mul_assoc,mul_comm (n/2) 2,hn]
  funext i
  have hi : p.a*i.val ≤ p.a*(n/2) + p.a*(n/2) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold clip bottom ceiling goal Global366.Orders.order
  omega
end Spec

def mesh (n J j : ℕ) := n*j/(2*J)

theorem mesh_mono (n J : ℕ) : Monotone (mesh n J) := by
  intro i j hij
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hij)

theorem mesh_end (n J : ℕ) (hJ : 0 < J) : mesh n J J = n/2 := by
  unfold mesh
  rw [mul_comm 2 J,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ hJ]

end
end Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Interlace
#print axioms Spec.finish
#print axioms mesh_end
