import CostOrbitNorm

namespace Global366.Twelve
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Real NumberField Polynomial IntermediateField Module
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

def Q (a : ℕ) : ℕ :=
  191581231380566414401*a^2 + 3334654441553405644800*a + 127333750523869023436800

def R (a : ℕ) : ℕ := 4096 * Q a

theorem R_pos (a : ℕ) : 0 < R a := by unfold R Q; positivity

variable {K : Type} [Field K] [CharZero K] {h : K}

def root (h : K) := (-143 + 180*h)/343

def oct (a z : K) := (z^4 + 18*z^2 - 27)^2 + 64*(a-1)*z^6

theorem quad_split (hh : h^2 = -3) (t : K) :
    sevenForm t = 343 * (root h - t) * (root (-h) - t) := by
  unfold root sevenForm
  linear_combination (32400/343) * hh

def realPart (a : K) :=
  248723408391936904396800 + 10379650050827594496064 * a

def imagPart (a : K) :=
  112631537397913331466240 - 3768282590269801443840 * a

theorem oct_root (hh : h^2 = -3) (a : K) :
    343^8 * oct a (root h) = realPart a + imagPart a * h := by
  let w := -143 + 180*h
  have h2 : w^2 = -76751 - 51480*h := by
    unfold w
    linear_combination 32400 * hh
  have h4 : w^4 = -2059855199 + 7902282960*h := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,h2]
    linear_combination (51480:K)^2 * hh
  have h6 : w^6 = 1378524526720849 - 500466773818440*h := by
    rw [show (6:ℕ) = 4+2 by decide,pow_add,h4,h2]
    linear_combination -(7902282960*51480) * hh
  have h8 : w^8 = -183095224498871755199 - 32555117278250218080*h := by
    rw [show (8:ℕ) = 4*2 by decide,pow_mul,h4]
    linear_combination (7902282960:K)^2 * hh
  have e : 343^8 * oct a (root h) =
      w^8 + (64*a-28)*343^2*w^6 + 270*343^4*w^4 - 972*343^6*w^2 + 729*343^8 := by
    unfold oct root w
    ring
  rw [e,h8,h6,h4,h2]
  unfold realPart imagPart
  ring

theorem oct_resultant (hh : h^2 = -3) (a : ℕ) :
    343^8 * oct (a:K) (root h) * oct (a:K) (root (-h)) = (R a:K) := by
  have hh' : (-h)^2 = -3 := by rw [neg_sq,hh]
  apply mul_left_cancel₀ (show (343:K)^8 ≠ 0 by norm_num)
  rw [oct_root hh,← mul_assoc, mul_comm (343^8) (_ + _),mul_assoc,oct_root hh']
  unfold R Q
  push_cast
  unfold realPart imagPart
  linear_combination -(112631537397913331466240 - 3768282590269801443840*(a:K))^2 * hh

end
end Global366.Twelve
open Global366.Twelve
#print axioms Q
#print axioms R
#print axioms R_pos
#print axioms root
#print axioms oct
#print axioms quad_split
#print axioms oct_root
#print axioms oct_resultant
