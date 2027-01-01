import AQ76Data
import AQ76Factor

namespace Erdos366.CascadeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {A : Env X} {I B C D J K : Sector} {p q : Plan} {H S s Y Z : ℝ}
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {F M : Law ι} {x y z : X → Vec ι}
variable {R : α → Type} [∀ i, Finite (R i)] [∀ i, AddCommGroup (R i)]

def image (W : World T) (w : W.Val (fun _ => X)) (ρ : ∀ i, Vec ι →+ R i)
    (v : X → Vec ι) : W.Val R := fun i t => ρ i (v (w i t))

def Piece (W : World T) (I J : Sector) (h : ℝ) (a b : W.Val R) :=
  W.Has (Probe.tap 0 : Probe T J R) b ∧
    W.Has (Probe.mask J 0 (up h) : Probe T I R) (a-b)

def mix (W : World T) (f : ∀ i, R i →+ R i →+ G i) (a b : W.Val R) : W.Val G :=
  fun i t => f i (a i t) (b i t)

theorem targets {a b : W.Val R} {h : ℝ}
    (l : J ≤ I) (d : D ≤ I) (k : K ≤ I)
    (f : ∀ i, R i →+ R i →+ G i)
    (ta : W.Has (Probe.tap 0 : Probe T J R) a)
    (tb : W.Has (Probe.tap 0 : Probe T D R) b) :
    ∃ z₂, Piece W I K h (mix W f a b) z₂ := by
  obtain ⟨ta,fa⟩ := World.has_tap.mp ta
  obtain ⟨tb,fb⟩ := World.has_tap.mp tb
  let g : ∀ i, R i → R i → G i := fun i u v => f i u v
  exact World.fragment k (World.has_tap.mpr
    ⟨(ta.mono l).map₂ (tb.mono d) g,fa.map₂ fb g⟩) (up h)

omit [Fintype X] [Nonempty X] in
theorem third {w : W.Val (fun _ => Stage p X ι)}
    (ha : W.Assigns (fun _ => env p A J ι) w)
    (ρ : ∀ i, Vec ι →+ R i) (tz : A.Typed D z) :
    W.Has (Probe.tap 0 : Probe T D R)
      (image W w ρ (fun a => z (previous p X ι a))) := by
  let g : ∀ i, Vec ι → R i := fun i => ρ i
  exact World.has_tap.mpr ⟨(ha.typed (.of_forall fun _ => carry_typed p J tz)).map g,
    (ha.zero.map (fun _ a => z (previous p X ι a))).map g⟩

end
end Erdos366.CascadeGate
