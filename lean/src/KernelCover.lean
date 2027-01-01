import KernelItem

namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def base : ℕ := 2^160

/-- A chain of determinant estimates. At its end either the range has
    been exhausted or the positive even denominator is too small. -/
def chain (D L H : ℕ) : List ℕ → Bool
  | [] => decide (H ≤ L ∨ H^2+3 < D*4)
  | w :: ws => item D H (w/base) (w%base) && chain D L (3*(w%base)) ws

theorem chain_sound {D L H x y : ℕ} {ws : List ℕ} (lo : L<x) (hi : x≤H)
    (hy : 0<y) (even : y%2=0) (eq : x^2+3=D*y^2) (good : chain D L H ws=true) :
    x/2 ∈ exceptions := by
  induction ws generalizing H with
  | nil =>
    simp only [chain,decide_eq_true_eq] at good
    have h1 := Nat.pow_le_pow_left hi 2
    have h2 := Nat.mul_le_mul_left D (Nat.pow_le_pow_left (by omega : 2≤y) 2)
    omega
  | cons w ws ih =>
    simp only [chain,Bool.and_eq_true] at good
    rcases le_or_gt x (3*(w%base)) with h|h
    · exact ih h good.2
    · exact item_sound (by omega) hy even eq hi good.1 h

abbrev Table := List (List ℕ × List ℕ)
def batch (L d : ℕ) : Table → Bool
  | [] => true
  | (s,t)::rs => chain (d^3) L (2^153) s && chain (3*d^3) L (2^153) t &&
      batch L (d+6) rs

def Covers (L a b : ℕ) : Prop :=
  ∀ {d c x y : ℕ}, a ≤ d → d < b → d%6=1 → (c=1 ∨ c=3) → L<x → x≤2^153 →
    0<y → y%2=0 → x^2+3=c*d^3*y^2 → x/2 ∈ exceptions

theorem certified {L a b : ℕ} (rs : Table) (ha : a%6=1)
    (len : b ≤ a + 6*rs.length) (h : batch L a rs=true) : Covers L a b := by
  intro d c x y hl hh hd hc lo hi hy even eq
  induction rs generalizing a with
  | nil => simp at len;omega
  | cons r rs ih =>
    obtain ⟨s,t⟩ := r
    simp only [batch,Bool.and_eq_true] at h
    by_cases he : d=a
    · subst d
      rcases hc with h1|h3
      · rw [h1,one_mul] at eq
        exact chain_sound lo hi hy even eq h.1.1
      · rw [h3] at eq
        exact chain_sound lo hi hy even eq h.1.2
    · simp only [List.length_cons] at len
      exact ih (a:=a+6) (by omega) (by omega) h.2 (by omega)

theorem join {L a b c : ℕ} (h : Covers L a b) (g : Covers L b c) : Covers L a c := by
  intro d z x y hl hh
  exact (lt_or_ge d b).elim (fun hb => h hl hb) (fun hb => g hb hh)

end Kernel366
#print axioms Kernel366.chain_sound
#print axioms Kernel366.certified
#print axioms Kernel366.join
