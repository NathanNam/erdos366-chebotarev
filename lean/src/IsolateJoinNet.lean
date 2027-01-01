import IsolateJoinCoord

namespace Global366.SlotEnergy.Component.Join
open Submodule GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K I J P Q : Type} [Field K]

open Interlace Splice
variable [NumberField K] {n : ℕ} {x y c d : K} {f : J → Profile (Aut K)} {q : Q → Profile (Aut K)}
  {old : Q → Coord n J → K} {r : Option J → ℕ}

structure Slot (x y c d : K) (old : Q → Coord n J → K) (r : Option J → ℕ)
    (q : Q → Profile (Aut K)) (f : J → Profile (Aut K)) (g : Aut K) (u : Freq) where
  inside : Aut K → Prop
  selected : inside g
  A : Net.System K n
  valid : A.Valid (profile inside) label x y c d (goal (profile inside) n)
  row : Coord n A.S ↪ Q
  col : A.S ↪ J
  input : Supported row (A.incoming (profile inside) (g,u)) (fun j => q j g u.val)
  target : Supported col (A.dst (g,u)) (fun j => f j g u.val)
  matrix_eq : ∀ i, 0 < A.incoming (profile inside) (g,u) i →
    old (row i) = pad (columns col n) (A.X.row i)
  ranks : ∀ i j, A.r i ≤ A.r j ↔ r (i.map col) ≤ r (j.map col)

theorem slot {g : Aut K} {u : Freq} (hd : x*d-y*c=1) (σ : K →+* ℂ) (D : Slot x y c d old r q f g u) :
    (∀ k, 0 < k → LinearIndependent K (atLevel (fun j=> q j g u.val) old k)) ∧
    Adapted (priorities n r) old (fun j=> q j g u.val) (monomials J n x y c d g).row (finalOrders f n g u.val) := by
  obtain ⟨ha,hb⟩ := D.valid.grades hd (g,u) σ
  refine ⟨fun k hk => D.input.independent D.matrix_eq hk (ha k),?_⟩
  exact transfer D.input D.matrix_eq (output_support (A:=D.A) (f:=f) D.selected D.target)
    (rank_preserved D.col D.ranks) (fun i _ => include_monomial D.col g i) hb

def compactPlan (hd : x*d-y*c=1) (σ : K →+* ℂ) (hr : Function.Injective r)
    (slots : ∀ (g:Aut K) (u:Freq), Nonempty (Slot x y c d old r q f g u)) : Plan x y n q f where
  old := old
  r := r
  unique := hr
  c := c
  d := d
  det := hd
  free g u hu := (slot hd σ (Classical.choice (slots g ⟨u,hu⟩))).1
  grades g u hu := (slot hd σ (Classical.choice (slots g ⟨u,hu⟩))).2

end
end Global366.SlotEnergy.Component.Join
open Global366.SlotEnergy.Component.Join
#print axioms slot
#print axioms compactPlan
