import AP76Product
import AP76Lower
import AP76Image

namespace Erdos366.Nested
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {U K V : Sector} {P Q : Plane} {d e H s Y S : ℝ} {r q : ℕ}
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
  {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {B C I J : Sector} {h : ℝ}
  {D E : α → Type}
  [∀ i, AddCommGroup (D i)] [∀ i, AddCommGroup (E i)]
  {x x' : W.Val D} {y y' : W.Val E}

variable {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι] {A : Env X}

/-- At an ordered gate the output is strictly interior in every common
ambient sector. First remove the right tail and then the left tail. -/
theorem interior (l : B ≤ I) (r' : C ≤ I) (g : Shares B C J) :
    ∃ U K V : Sector, I.Bisect U K ∧ U.Bisect J V := by
  have hl : I.lo < J.lo := lt_of_le_of_lt
    (Sector.mem_iff.mp (l (show B.hi ∈ B from ⟨B.lt.le,le_rfl⟩))).1 g.1
  have hr : J.hi < I.hi := lt_of_lt_of_le g.2.1
    (Sector.mem_iff.mp (r' (show C.lo ∈ C from ⟨le_rfl,C.lt.le⟩))).2
  let M : Sector := ⟨I.lo,J.hi,hl.trans J.lt⟩
  obtain ⟨R,hR⟩ := Sector.split_of_left (I := I) (J := M) rfl hr
  obtain ⟨L,hL⟩ := Sector.split_of_right (I := M) (K := J) hl rfl
  exact ⟨M,R,L,.inl hR,.inr hL⟩

/- At a literal product no seeds are needed before the cuts. -/
omit [Nonempty X] [Fintype ι] [DecidableEq ι] in
theorem literal {D₁ D₂ : Type} {L : PriceModel} {body : Body L X}
    (l : B ≤ I) (r' : C ≤ I) {p : X → D₁} {v : X → D₂}
    (F : D₁ → D₂ → ι → ℤ)
    (tp : A.Typed B p) (tv : A.Typed C v)
    (hp : Holds body (tap L 0 p)) (hv : Holds body (tap L 0 v)) :
    A.Typed I (fun w => F (p w) (v w)) ∧
      Holds body (tap L 0 (fun w => F (p w) (v w))) := by
  refine ⟨?_,compute hp hv ?_⟩
  · intro u w h'
    exact congrArg₂ F (tp.mono l h') (tv.mono r' h')
  · intro u w ep ev
    exact congrArg₂ F ep ev

/-- The uncut product of the approximate inputs is the chosen finite
image of the old vector. Compare the actual two-cut output with any
fragment of the exact product, allowing an arbitrary scalar exterior floor. -/
theorem gate (m : I.Bisect U K) (n : U.Bisect J V)
    (a : Sites Y S H r I U K P d) (b : Sites (Y+S) S H q U J V Q e)
    (hH : 0 ≤ H) (hs : 0 ≤ s) {v : X → ι → ℤ} (tv : A.Typed I v)
    (w : W.Val (fun _ => Space X ι r q))
    (hw : W.Sees (readings T (scene A U K J V ι r q) v P Q d e H s) w)
    (φ : ∀ i, (ι → ℤ) →+ G i) (f : ∀ i, D i →+ E i →+ G i)
    (l : B ≤ I) (r' : C ≤ I) (g : Shares B C J) (hh : 0 ≤ h)
    (tx : W.Typed B x) (tx' : W.Typed B x') (ty : W.Typed C y) (ty' : W.Typed C y')
    (fx : W.At 0 x) (fx' : W.At 0 x') (fy : W.At 0 y) (fy' : W.At 0 y')
    (dx : W.At (up h) (x-x')) (dy : W.At (up h) (y-y'))
    (match_product : ∀ᶠ i in u, ∀ u, f i (x' i u) (y' i u) = φ i (input v r q (w i u)))
    (z : W.Val G) (tz : W.Typed J z)
    (frag : ∃ a₀ : ℝ, W.Has
      (Probe.mask J (up a₀) (up (min (h/3) (s*H))) : Probe T I G)
      ((fun i u => f i (x i u) (y i u)) - z)) :
    W.At (up (min (h/3) (s*H))) ((fun i u => φ i (output (w i u))) - z) := by
  obtain ⟨a₀,fr⟩ := frag
  have j := n.left_le.trans m.left_le
  obtain ⟨t₂,second,_⟩ := image_pair m n a b hH hs tv w hw φ
  have raw := raw_change f l r' j g hh tx tx' ty ty' fx fx' fy fy' dx dy
  have first : W.Has (Probe.mask J 0 (up (h/3)) : Probe T I G)
      ((fun i u => f i (x i u) (y i u)) -
       (fun i u => φ i (input v r q (w i u)))) := by
    refine raw.congr (match_product.mono fun i hi => ?_)
    funext u
    rw [hi]
    rfl
  exact transmit j t₂.typed tz first second fr

end
end Erdos366.Nested
