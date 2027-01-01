import CA77Product
import AR76Natural
import JetFork
namespace Erdos366.CoordinateGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Erdos366.RingGate Erdos366.QuotientTerm
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open scoped Classical

variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
variable {R : Type} [CommRing R] [Finite R] {I J : Sector}
    {P : Probe T J (fun _ => R)} {x y : W.Val (fun _ => R)}

/-- Multiplication by a constant can be done before choosing any
representative in the output sector. -/
theorem focus_scale (le : J ≤ I) (d : R)
    (closed : P.pull (up 0) (fun _ => AddMonoidHom.mulLeft d) ≤ P)
    (h : W.Has (P.focus I (up 0)) x) :
    W.Has (P.focus I (up 0)) (fun i w => d * x i w) := by
  have ha := h.mono (Probe.focus_mono le closed)
  rw [← Probe.pull_focus _ _ _ le] at ha
  exact (World.has_pull.mp ha).2

/-- Recover a reading on precisely the representative selected by
the term computation, even with a height-dependent exterior floor. -/
theorem fragment_jet (le : J ≤ I) (lo : Probe.tap (up 0) ≤ P)
    {h : ℝ} (hi : P ≤ Probe.tap (up h)) (focused : W.Has (P.focus I (up 0)) x)
    (fr : Fragment W I J x y) : W.Has P y := by
  have ht := focused.mono (Probe.focus_mono le lo)
  rw [Probe.focus_tap _ le,up_zero] at ht
  have he := (at_height le ht fr h).2
  rw [← up_zero] at he
  exact (World.has_focus_iff le hi fr.1 he).mp focused

variable {b : ℕ}
def readAt (W : World T) (hb : 0 < b) (δ : R) (k : Fin b)
    (x : W.Val (fun _ => Extension b δ)) : W.Val (fun _ => R) :=
  fun i w => coeff hb δ k (x i w)

/-- A single focused reading for the actual product coefficient. No
independent choice of a representative for each summand is required. -/
theorem assemble (le : J ≤ I) (hb : 0 < b) (δ : R)
    (closed : ∀ d : R, P.pull (up 0) (fun _ => AddMonoidHom.mulLeft d) ≤ P)
    {a c : W.Val (fun _ => Extension b δ)}
    (pair : ∀ i j, W.Has (P.focus I (up 0)) (readAt W hb δ i a * readAt W hb δ j c))
    (k : Fin b) : W.Has (P.focus I (up 0)) (readAt W hb δ k (a*c)) := by
  let q : Fin b → Fin b → W.Val (fun _ => R) := fun i j t w =>
    factor δ k i j * ((readAt W hb δ i a * readAt W hb δ j c) t w)
  have e : readAt W hb δ k (a*c) = ∑ i, ∑ j, q i j := by
    funext t w
    simp only [Finset.sum_apply,q,readAt,Pi.mul_apply,coeff_product]
  rw [e]
  exact World.has_sum fun i _ => World.has_sum fun j _ =>
    focus_scale le _ (closed _) (pair i j)

end
end Erdos366.CoordinateGate
