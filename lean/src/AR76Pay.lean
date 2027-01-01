import AR76Path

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

variable {X Y Z ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] [Fintype ι] [DecidableEq ι]
    {A : Env X} {B : Env Y} {C : Env Z} {I J : Sector} {H S s a : ℝ}

variable {L : PriceModel} {b : Body L X} {p : Path A B} {q : Path B C} {E F : ℝ}

def Regular (p : Path A B) (b : Body L X) (s E : ℝ) :=
  let b' := p.body b s
  let Δ := b'.cost B - b.cost A - p.seeds L s
  b'.Sep ∧ 0 ≤ Δ ∧ Δ ≤ E ∧
    (∀ {U : Type} (v : X → U), Holds b (tap L 0 v) →
      Holds b' (tap L 0 (v ∘ p.back))) ∧
    ∀ c : Body L X, |((b'+c.comap p.back).cost B - b'.cost B) -
      ((b+c).cost A - b.cost A)| ≤ E

theorem base_regular (hb : b.Sep) : Regular (stay A) b s 0 := by
  refine ⟨hb,?_,?_,?_,?_⟩
  · simp [stay]
  · simp [stay]
  · intro U w h
    exact h
  · intro c
    simp [stay]

omit [Nonempty X] in
theorem regular_follow (hp : Regular p b s E) (hq : Regular q (p.body b s) s F) :
    Regular (follow p q) b s (E+F) := by
  unfold Regular at hp hq ⊢
  dsimp only [follow] at hp hq ⊢
  obtain ⟨_,a₁,a₂,ha,ea⟩ := hp
  obtain ⟨sep,b₁,b₂,hb,eb⟩ := hq
  refine ⟨sep,by linarith only [a₁,b₁],by linarith only [a₂,b₂],?_,?_⟩
  · intro U v h
    exact hb _ (ha v h)
  · intro c
    obtain ⟨u,v⟩ := abs_le.mp (ea c)
    have m := eb (c.comap p.back)
    rw [Body.comap_comap] at m
    obtain ⟨w,t⟩ := abs_le.mp m
    exact abs_le.mpr ⟨by linarith only [u,w],by linarith only [v,t]⟩

theorem regular_cut {g : Plan} {v : X → Vec ι} (hg : Ready g I J a S H)
    (hH : 0 ≤ H) (hs : 0 ≤ s) (hS : 1 ≤ S) (hb : b.Sep) (tv : A.Typed I v)
    (fv : Holds b (tap L 0 v)) (hv : ∀ w, Bound a (v w)) :
    let p := cutPath g A J v H
    Regular p b s (allowance (Fintype.card ι) s H S) ∧
      Holds (p.body b s) (tap L 0 output) := by
  obtain ⟨sep,_,t,a₁,a₂,e⟩ := paid hg hH hs hS hb tv fv hv
  refine ⟨⟨sep,a₁,a₂,?_,?_⟩,t⟩
  · intro U w f
    exact preserve w f
  · intro c
    have u := e c
    unfold pull at u
    rw [Body.comap_comap] at u
    exact u

end
end Erdos366.QuotientTerm
