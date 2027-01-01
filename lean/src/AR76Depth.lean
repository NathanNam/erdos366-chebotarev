import AR76Realize
import AR76Step

namespace Erdos366.QuotientTerm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {β δ : Type} {I B C J : Sector} {h r : ℝ}
    {t v : Tree β δ} {f : δ → ∀ i, G i →+ G i →+ G i} {x : β → W.Val G} {y z : W.Val G}

theorem compare_runs (ht : Ordered I t) (hx : Available W x t)
    (hy : Approx W I f x h t y) (hz : Approx W I f x h t z)
    (hr : 0 ≤ r) (bound : r * 3^depth t ≤ 3*h) :
    W.Has (Probe.tap 0 : Probe T (rootSector t) G) y ∧
    W.Has (Probe.tap 0 : Probe T (rootSector t) G) z ∧
    W.At (up r) (y-z) := by
  induction t generalizing y z r with
  | leaf B n =>
    change y = x n at hy
    change z = x n at hz
    subst y z
    exact ⟨hx,hx,by rw [sub_self]; exact World.at_zero⟩
  | node J m l k il ik =>
    obtain ⟨a,b,ha,hb,py⟩ := hy
    obtain ⟨a',b',ha',hb',pz⟩ := hz
    rw [depth] at bound
    obtain ⟨rh,bl,bk⟩ := height_split hr bound
    obtain ⟨ta,ta',da⟩ := il ht.2.2.1 hx.1 ha ha' (by positivity) bl
    obtain ⟨tb,tb',db⟩ := ik ht.2.2.2 hx.2 hb hb' (by positivity) bk
    exact ⟨py.1,pz.1,step (inside ht.2.2.1) (inside ht.2.2.2) ht.1 ht.2.1
      (f m) hr rh ta ta' tb tb' da db py pz⟩

theorem shadow (ht : Ordered I t) (hx : Available W x t)
    (hy : Approx W I f x h t y) (hz : Realizes W I f x t z)
    (hr : 0 ≤ r) (bound : r * 3^depth t ≤ 3*h) : W.At (up r) (y-z) :=
  (compare_runs ht hx hy (specialize_run ht hx hz h).1 hr bound).2.2

/-- Realizations need not coincide as functions, even with identical leaves. -/
theorem independent (ht : Ordered I t) (hx : Available W x t)
    (hy : Realizes W I f x t y) (hz : Realizes W I f x t z) (r : ℝ) :
    W.At (up r) (y-z) := by
  let e := max r 0
  have he : 0 ≤ e := le_max_right _ _
  have m := shadow ht hx (specialize_run ht hx hy (e * 3^depth t / 3)).1 hz he
    (by linarith)
  exact m.cool (fun t => by simpa only [temp_up] using (show r ≤ e from le_max_left _ _))

end
end Erdos366.QuotientTerm
