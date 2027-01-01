import LevelArchF
import LevelArchQ

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch
open GainLink.Packet GainLink NumberField Finset Interlace
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000

open RealLocal
def central (n : ℕ) : Form :=
  factor n • outer tValues tValues + (Orders.J n/2) • outer aValues aValues

def opposing (n j : ℕ) : Form :=
  factor n • outer tValues tValues - (Orders.J n/2 + LevelClip.total 1 1 n j) • outer aValues aValues

def price (n j : ℕ) : ℝ :=
  factor n * Fixed.intervalA + Orders.J n / 2 * Asource + LevelClip.scheduleCharge n j

theorem evaluate {n j : ℕ} (he : Even n) (hj : 0 < j) :
    kernel (central n) (opposing n j) = price n j := by
  have ho : opposing n j = central n -
      (Orders.J n + LevelClip.total 1 1 n j) • outer aValues aValues := by
    funext l m
    simp only [opposing,central,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hd : Reflection.mirror grid aValues aValues = Dsource := LevelClip.grid_D
  rw [ho]
  have h0 : central n = central n - (Orders.J n + LevelClip.total 1 1 n j) • (0 : Form) := by simp
  conv_lhs =>
    arg 1
    rw [h0]
  rw [sub,scale,pure,hd,central,add,scale,scale,ordinary,ordinary,unit_eq,mark_eq,
    price,Asource,LevelClip.scheduleCharge_eq he hj]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch
#print axioms evaluate
