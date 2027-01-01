import V57Inverse
namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {X : Type} [TopologicalSpace X] {A : ClosedRing X}
variable {f g : X → ℂ}
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
variable {n : Type} {m l : X → Matrix n n ℂ} {u v : X → n → ℂ}
variable [CompactSpace X] [Fintype n] [DecidableEq n]
variable {E : Type} {s : X → Stage n}

def InRing (A : ClosedRing X) (s : X → Stage n) : Prop :=
  Mat A (fun x => (s x).X) ∧ Vec A (fun x => (s x).W) ∧ Ap A (fun x => (s x).gain)

omit [CompactSpace X] [DecidableEq n] in
theorem in_turn (hs : InRing A s) (hm : Mat A m) :
    InRing A (fun x => turned (m x) (s x)) :=
  ⟨mat_mul (mat_mul hm hs.1) (mat_t hm),mat_action hm hs.2.1,hs.2.2⟩

theorem in_step (d : Node E n) (hs : InRing A s) (hn : ∀ x, ‖(s x).X‖ < 1) :
    InRing A (fun x => step d (s x)) := by
  obtain ⟨hm,hu,hg⟩ := hs
  have hi := mat_denom hm hn d.strict
  have ht := mat_mul (mat_const d.T) hi
  have hh := mat_action hm (vec_const (star d.h))
  have hw := vec_add (vec_add hu (vec_const d.h)) hh
  have hq := vec_dot (vec_const (star d.h))
    (vec_add (vec_add (vec_add hu hu) (vec_const d.h)) hh)
  have hr := vec_dot hw (mat_action (mat_mul (mat_const d.C) hi) hw)
  exact ⟨mat_mul (mat_mul ht (mat_add hm (mat_const d.Cᴴ))) (mat_const (d.T.map star)⁻¹),
    mat_action ht hw, ap_add hg (ap_sub hq hr)⟩

variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (w : n → ℂ) (ds : List (Node E n)) (V : X → E)

theorem in_run (hr : ∀ d ∈ ds, Mat A (fun x => d.rot (V x)))
    (hd : ∀ x, ∀ d ∈ ds, Admissible d.rot (V x)) :
    InRing A (fun x => run w (V x) ds) := by
  induction ds with
  | nil => exact ⟨mat_const 0,vec_const w,ap_const 0⟩
  | cons d l ih =>
    have hl (x : X) (a : Node E n) (ha : a ∈ l) := hd x a (List.mem_cons_of_mem d ha)
    have hs := ih (fun a ha => hr a (List.mem_cons_of_mem d ha)) hl
    have ht := in_turn hs (hr d List.mem_cons_self)
    apply in_step d ht
    intro x
    exact rotate_strict (regular_run w (hl x)).2.1.2 (hd x d List.mem_cons_self).2

end
end Erdos366.Phase
