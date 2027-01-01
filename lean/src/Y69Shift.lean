import Y69Law
import A64Floor

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone Erdos366.Columns
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
open Erdos366.Action

variable {R : Type} [CommRing R] (C : Coeff u R X) (a b : R)
variable {P Q : BProbe L I X} {x y : ℝ}

theorem lift_floor (a₀ : Plane) (h : Realizes C a b P x) :
    let M := P.raw.shift a₀
    let G := M.transfer (C.act a) (Probe.tap a₀)
    G = M.pull a₀ (C.act b) ∧ G.cap a₀ = BProbe.scale u I x := by
  dsimp only
  rw [← shift_ker, pull_shift_zero]
  constructor
  · rw [h.1]
    rfl
  · rw [Probe.cap,Probe.len_shift,add_sub_cancel_right,← h.2,BProbe.scale_cap]

end
end Erdos366.Cyclic
