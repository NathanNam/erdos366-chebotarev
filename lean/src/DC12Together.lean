import DC12Compare

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
open NumberField
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts
open Erdos366.UniformStep (width)
variable {β E : Type} [Field E] [NumberField E] {G H : ℕ}
variable {σ : Type} [Fintype σ] {C : ℝ} {k e m : ℕ}
  {P : Pair β E → σ → List (Entry β E)} {D : Pair β E → ℕ → ℝ}
  {n : σ → ℕ} {T : σ → ℝ} {J : List (Pair β E)} {b c : Pair β E × Piece}

/-- One array on the full slot space, all levels and all choices of
candidate, symbol and nonnegative filler heights at once. -/
def Together (G : ℕ) (J : List (Pair β E)) (P : Pair β E → σ → List (Entry β E))
    (D : Pair β E → ℕ → ℝ) (e k : ℕ) (n : σ → ℕ) (T : σ → ℝ)
    (x : Fin (size G (budget J P e k)) → σ → ℝ) :=
  (∀ u s, 0 ≤ x u s ∧ x u s < T s) ∧
  ∀ (a : Fin G) (j : Fin (G^2)) (s : σ),
    x (candidate (budget J P e k) a j) s = 0 ∧
    ∀ (h : Pair β E → ℝ) (hh : ∀ i, 0 ≤ h i),
      Tiles (fun r => x r s) (T s) (entries J P D e k n a j s h hh)

theorem all_tiles (G : ℕ) (nd : J.Nodup) (all : ∀ i, i ∈ J)
    (hc : 0 ≤ C) (ok : ∀ i s, Pattern left width C (P i s))
    (labels : ∀ i s, ∀ r ∈ P i s, (r.leaf,r.aut) = i)
    (he : 0 < e) (hi : ∀ i, C+1 < D i 0) (inc : ∀ i, ∀ r < k, 1 ≤ step (D i) e r)
    (hn : ∀ s, n s ≤ k) (ht : ∀ s, 0 < T s)
    (balance : ∀ i s, D i (n s) + total width (P i s) = T s) :
    ∃ x, Together G J P D e k n T x := by
  have each := fun a : Fin G => tiles hc ok labels he hi inc hn ht balance
    (distinct_slots all he a)
  choose X hx using each
  let F := budget J P e k
  let x := fun (j : Fin (size G F)) => X (owner G F j) j
  refine ⟨x,fun u s => (hx (owner G F u)).1 u s,?_⟩
  intro a j s
  have free : ∀ b ∈ active P D e k, slot J P D e k a b ≠ candidate F a j :=
    fun b hb => ne_of_gt (candidate_before all he a j hb)
  obtain ⟨zero,fit⟩ := (hx a).2 _ free
  constructor
  · change X (owner G F (mark F a j.val)) _ s = _
    rw [owner_mark]
    exact zero s
  · intro h hh
    apply tiles_congr (fit s J nd all h hh)
    intro r hr
    change X (owner G F r.1) r.1 s = X a r.1 s
    have hr' : r ∈ entries J P D e k n a j s h hh := hr
    rw [show owner G F r.1 = a from owner_entry hr']

end
end Erdos366.GroupOrder
