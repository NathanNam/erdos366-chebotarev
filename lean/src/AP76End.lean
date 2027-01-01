import AP76Image
import AP76Cost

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

/-- Two successive cuts with their actual pair of assignments, six non-floor
taps, two subtractions and one bound for any old perturbation. -/
theorem two_cuts {Y S H : ℝ} (hY : 0 ≤ Y) (hS : 1 ≤ S) (hH : 0 ≤ H) :
    ∃ r q : ℕ, ∀ I U K J V : Sector, I.Bisect U K → U.Bisect J V →
    ∃ (P : Plane) (d : ℝ) (Q : Plane) (e : ℝ),
    Sites Y S H r I U K P d ∧ Sites (Y+S) S H q U J V Q e ∧
    ∀ {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
      (x : X → ι → ℤ), (∀ w i, ((x w i).natAbs : ℝ) ≤ Real.exp Y) →
    ∀ {A : Env X}, A.Typed I x → ∀ s : ℝ, 0 ≤ s →
    let Γ := scene A U K J V ι r q
    (∀ (w : Space X ι r q) (i : ι), ((output w i).natAbs : ℝ) ≤ Real.exp (Y + 2*S)) ∧
    (∀ {L : PriceModel} {b : Body L X}, b.Sep → Holds b (tap L 0 x) →
      let C := build b x r q P Q d e H s
      let Δ := C.cost Γ - b.cost A - pricePair L U K J V ι r q d e s
      let E := allowance (Fintype.card ι) s H S
      C.Sep ∧ Γ.Typed I (input x r q) ∧ Holds C (tap L 0 (input x r q)) ∧
        Γ.Typed U interim ∧ Holds C (tap L 0 interim) ∧
        Γ.Typed J output ∧ Holds C (tap L 0 output) ∧
        0 ≤ Δ ∧ Δ ≤ E ∧ ∀ c : Body L X,
          |((C + (c.comap Prod.fst).comap Prod.fst).cost Γ - C.cost Γ) -
            ((b+c).cost A - b.cost A)| ≤ E) ∧
    ∀ {α : Type} {u : Ultrafilter α} (T : Series u) {G : α → Type} [∀ i, Finite (G i)]
        [∀ i, AddCommGroup (G i)] (φ : ∀ i, (ι → ℤ) →+ G i),
      ((Probe.mask J 0 (up (s*H)) : Probe T I G).read
        (fun i w => φ i (input x r q w - output w)) : Read T (fun _ : α => Γ)) ≤
        readings T Γ x P Q d e H s := by
  obtain ⟨r,q,o⟩ := both_sites hY hS hH
  refine ⟨r,q,?_⟩
  intro I U K J V h k
  obtain ⟨P,d,Q,e,a,b'⟩ := o I U K J V h k
  refine ⟨P,d,Q,e,a,b',?_⟩
  intro ι X _ _ _ _ x hv A tx s hs
  refine ⟨Nested.size b'.2.1,?_,?_⟩
  · intro L b hb hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := typed_floors hb tx hx U K J V r q P Q d e H s
    obtain ⟨h₈,h₉⟩ := net_pair h k a b' hH hs hS hb tx hx hv
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,perturb_pair h k a b' hH hs hS hb tx hx hv⟩
  · intro α u T G _ _ φ
    exact read_pair h k a b' hH hs tx φ

end
end Erdos366.Nested
