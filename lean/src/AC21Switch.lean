import AC21Length

namespace Erdos366.Prefix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
  {X Y D : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]
  [Finite D] [AddCommGroup D]
  (b t : Plane) (f : D →+ X) (r : X →+ Y)
local notation "Obs" => Probe S I
local notation "PX" => Probe S I (fun _ => X)
local notation "PD" => Probe S I (fun _ => D)
local notation "PY" => Probe S I (fun _ => Y)

variable {Z : Type} [Finite Z] [AddCommGroup Z] (g : D →+ Z) (i : Z →+ Y)

/-- Equal composites give equal readings. Intermediate floor taps cost
nothing because their arguments are functions of the input. -/
theorem square (J : PY) (he : ∀ x, r (f x) = i (g x)) :
    (J.pull b (fun _ => r)).pull b (fun _ => f) =
    (J.pull b (fun _ => i)).pull b (fun _ => g) := by
  have same (W : World S) (x : W.Val (fun _ => D)) :
      W.Has ((J.pull b (fun _ => r)).pull b (fun _ => f)) x ↔
        W.Has ((J.pull b (fun _ => i)).pull b (fun _ => g)) x := by
    rw [World.has_pull,World.has_pull,World.has_pull,World.has_pull]
    refine and_congr_right fun hx => ?_
    rw [and_iff_right (hx.post_tap (fun _ => f)),and_iff_right (hx.post_tap (fun _ => g))]
    apply iff_of_eq
    apply congrArg (W.Has J)
    exact funext fun j => funext fun w => he (x j w)
  exact le_antisymm (Probe.le_iff.mpr fun W x => (same W x).mpr)
    (Probe.le_iff.mpr fun W x => (same W x).mp)

theorem tap_square (hb : ∀ z ∈ I, temp z b ≤ temp z t)
    (hi : Function.Injective i) (he : ∀ x, r (f x) = i (g x)) :
    (known S I b t r).pull b (fun _ => f) = known S I b t g := by
  unfold known
  rw [square b f r g i _ he,full_pull b t i hb hi]

end
end Erdos366.Prefix
