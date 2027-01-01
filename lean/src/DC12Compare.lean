import DC12List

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
variable {a z : Fin G} {j : Fin (G^2)} {s : σ} {h : Pair β E → ℝ} {hh : ∀ i, 0 ≤ h i}

theorem entry_before (all : ∀ i, i ∈ J) (he : 0 < e) (hn : n s ≤ k)
    (hb : b ∈ active P D e k) (out : b ∉ active P D e (n s))
    {r : Raw (size G (budget J P e k)) β E} (hr : r ∈ entries J P D e k n a j s h hh) :
    r.1 < slot J P D e k a b := by
  rcases entry_cases hr with eq|⟨p,hp,eq⟩
  · rw [eq]
    exact candidate_before all he a j hb
  · rw [eq]
    exact before_unused all he a hn hp hb out

theorem owner_lt {F : ℕ} {p q : Fin (size G F)} (h : owner G F p < owner G F q) :
    q < p := by
  have hw : 0 < widthSlots G F := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.isLt)
  by_contra! bad
  have le : p.val / widthSlots G F ≤ q.val / widthSlots G F := Nat.div_le_div_right bad
  have v := (Nat.div_lt_iff_lt_mul hw).mpr (show q.val < G*widthSlots G F from q.isLt)
  simp only [owner,Fin.lt_def,Fin.val_rev] at h
  omega

theorem prior_level (hz : z < a) {p : Fin (size G (budget J P e k))}
    (old : owner G (budget J P e k) p = z) {r : Raw (size G (budget J P e k)) β E}
    (hr : r ∈ entries J P D e k n a j s h hh) : r.1 < p := by
  apply owner_lt
  rw [old,owner_entry hr]
  exact hz

end
end Erdos366.GroupOrder
