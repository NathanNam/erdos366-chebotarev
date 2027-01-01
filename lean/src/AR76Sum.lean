import AR76Read
import AR76Pay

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

def FloorLeaves {L : PriceModel} (b : Body L X) (x : β → X → Vec ι) (t : Tree β δ) :=
  Leaves (fun _ n => Holds b (tap L 0 (x n))) t

def Priced (S H : ℝ) (x : β → X → Vec ι) (t : Tree β δ) (p : Path A B) (v : Y → Vec ι) :=
  ∀ {L : PriceModel} {b : Body L X}, b.Sep → FloorLeaves b x t →
    ∀ s : ℝ, 0 ≤ s →
    Regular p b s ((nodes t : ℝ) * allowance (Fintype.card ι) s H S) ∧
      Holds (p.body b s) (tap L 0 v)

omit [Nonempty X] [Fintype ι] [DecidableEq ι] in
theorem floor_pull {L : PriceModel} {b : Body L X} {E : ℝ} (hp : Regular p b s E)
    (hx : FloorLeaves b x t) : FloorLeaves (p.body b s) (throughPath p x) t := by
  induction t with
  | leaf D n => exact hp.2.2.2.1 (x n) hx
  | node _ _ _ _ il ir => exact ⟨il hx.1,ir hx.2⟩

omit [Nonempty X] in
theorem price_node {g : Plan} (hg : Ready g I J a S H) (hH : 0 ≤ H) (hS : 1 ≤ S)
    (ht : Ordered I (.node J m l k)) (tv : B.Typed (rootSector l) v)
    (tw : C.Typed (rootSector k) w)
    (hv : ∀ z, Bound a (raw q (F m) v w z))
    (hl : Priced S H x l p v) (hk : Priced S H (throughPath p x) k q w) :
    Priced S H x (.node J m l k) (attachNode p q g J (F m) v w H) output := by
  intro L b hb hx s hs
  obtain ⟨ul,vl⟩ := hl hb hx.1 s hs
  obtain ⟨uk,vk⟩ := hk ul.1 (floor_pull ul hx.2) s hs
  have ve := uk.2.2.2.1 v vl
  obtain ⟨ty,fy⟩ := literal (inside ht.2.2.1) (inside ht.2.2.2)
    (fun x y => F m x y) (tv.comp q.local_map) tw ve vk
  obtain ⟨uc,vc⟩ := regular_cut hg hH hs hS uk.1 ty fy hv
  have e := regular_follow (regular_follow ul uk) uc
  rw [nodes, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul]
  exact ⟨e,vc⟩

end
end Erdos366.QuotientTerm
