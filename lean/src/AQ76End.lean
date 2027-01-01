import AQ76Track
import AQ76Cost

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

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {I B C D J K : Sector} {H S : ℝ}

theorem small_finite (ι G : Type) [Fintype ι] [AddCommGroup G] [Finite G] :
    Finite (Small ι G) := by
  let _ : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  unfold Small
  infer_instance

/-- Choices precede the scale, finite body, world, and additive maps.
The same four cuts work in the two conclusions. -/
theorem two_gates (F M : Law ι) (l : B ≤ I) (r : C ≤ I) (d : D ≤ I)
    (g : Shares B C J) (g' : Shares J D K)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hH : 0 ≤ H) (hS : 1 ≤ S) :
    ∃ (m n : ℝ) (p q : Plan),
    let Y := a+b+m
    let Z := Y+2*S+c+n
    m = Real.log (1 + ∑ j, rowMass F j) ∧ n = Real.log (1 + ∑ j, rowMass M j) ∧
    (∀ j, rowMass F j ≤ Real.exp m) ∧ (∀ j, rowMass M j ≤ Real.exp n) ∧
    Ready p I J Y S H ∧ Ready q I K Z S H ∧
    ∀ {X : Type} [Fintype X] [Nonempty X] {A : Env X} {x y z : X → Vec ι},
      A.Typed B x → A.Typed C y → A.Typed D z →
      (∀ w, Bound a (x w)) → (∀ w, Bound b (y w)) → (∀ w, Bound c (z w)) →
    ∀ s : ℝ, 0 ≤ s →
    let v := product F x y
    let v' := feed p M z
    (∀ w, Bound Y (v w)) ∧ (∀ w : Stage p X ι, Bound (Y+2*S) (output w)) ∧
    (∀ w, Bound Z (v' w)) ∧ (∀ w : Full p q X ι, Bound (Z+2*S) (output w)) ∧
    (∀ {L : PriceModel} {b₀ : Body L X}, b₀.Sep → Holds b₀ (tap L 0 x) →
      Holds b₀ (tap L 0 y) → Holds b₀ (tap L 0 z) → Charges p q A J K v v' b₀ H S s) ∧
    ∀ {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
      {w : W.Val (fun _ => Full p q X ι)}, W.Sees (joined T p q A J K v v' H s) w →
    ∀ {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)] (φ : ∀ i, Vec ι →+ G i),
      letI : ∀ i, Finite (Small ι (G i)) := fun i => small_finite ι (G i)
      Tracks W p q I J K v z (s*H) w (fun i => cast ι (G i))
        (fun i => factor M (φ i)) φ := by
  obtain ⟨m,em,hm,hF⟩ := mass_exists F
  obtain ⟨n,en,hn,hM⟩ := mass_exists M
  obtain ⟨p,hp⟩ := plan_exists l r g (show 0 ≤ a+b+m by linarith) hS hH
  obtain ⟨q,hq⟩ := plan_exists (retained hp) d g'
    (show 0 ≤ a+b+m+2*S+c+n by linarith) hS hH
  refine ⟨m,n,p,q,em,en,hF,hM,hp,hq,?_⟩
  intro X _ _ A x y z tx ty tz hx hy hz s hs v v'
  have hv : ∀ w, Bound (a+b+m) (v w) := fun w => grow hF (hx w) (hy w)
  have hu := feed_bound hp hM hz
  refine ⟨hv,fun w => Nested.size hp.2.2.2.2.1 w,hu,fun w => Nested.size hq.2.2.2.2.1 w,?_,?_⟩
  · intro L b₀ sep fx fy fz
    exact two_cost hp hq hH hs hS l r d tx ty tz sep fx fy fz hv hu
  · intro α u T W w hw G _ _ φ
    let _ : ∀ i, Finite (Small ι (G i)) := fun i => small_finite ι (G i)
    exact chain hp hq hH hs d g' (product_typed F l r tx ty) tz hw
      (fun i => cast ι (G i)) (fun i => factor M (φ i)) φ (fun i => factor_cast M (φ i))

end
end Erdos366.CascadeGate
