import AR76Design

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
variable {t l k : Tree β δ} {m : δ} {F : δ → Law ι}
    {x : β → X → Vec ι} {a₀ : β → ℝ} {p : Path A B} {q : Path B C}
    {v : Y → Vec ι} {w : Z → Vec ι}
def raw (q : Path B C) (D : Law ι) (v : Y → Vec ι) (w : Z → Vec ι) :=
  fun z => D (v (q.back z)) (w z)

def attachNode (p : Path A B) (q : Path B C) (g : Plan) (J : Sector) (D : Law ι)
    (v : Y → Vec ι) (w : Z → Vec ι) (H : ℝ) :=
  follow (follow p q) (cutPath g C J (raw q D v w) H)

omit [Fintype X] [Nonempty X] in
theorem observe_node {g : Plan} (hg : Ready g I J a S H) (hH : 0 ≤ H)
    (tv : C.Typed I (raw q (F m) v w))
    (hl : Observed I H F x l p v) (hk : Observed I H F (throughPath p x) k q w) :
    Observed I H F x (.node J m l k) (attachNode p q g J (F m) v w H) output := by
  intro α u T W s hs z hz G _ _ φ f hf
  let endPath := cutPath g C J (raw q (F m) v w) H
  obtain ⟨hab,he⟩ := sees_both (p := follow p q) (q := endPath) hz
  obtain ⟨ha,hb⟩ := sees_both (p := p) (q := q) hab
  let z₀ := backVal W endPath z
  let x₁ := image W (backVal W q z₀) φ v
  let x₂ := image W z₀ φ w
  refine ⟨x₁,x₂,hl hs ha φ f hf,hk hs hb φ f hf,?_⟩
  obtain ⟨ty,mask,_⟩ := image_pair hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 hH hs tv z he φ
  refine ⟨ty,mask.congr (.of_forall fun i => ?_)⟩
  funext r
  change φ i (F m (v (q.back (z₀ i r))) (w (z₀ i r))) - φ i (output (z i r)) =
    f m i (φ i (v (q.back (z₀ i r)))) (φ i (w (z₀ i r))) - φ i (output (z i r))
  rw [hf m i]

end
end Erdos366.QuotientTerm
