import DC12Rank
import DC12Length
import DB12Placement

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

def cap (P : Pair β E → σ → List (Entry β E)) (i : Pair β E) :=
  (∑ s, (P i s).length)+1

def used0 (P : Pair β E → σ → List (Entry β E)) (D : Pair β E → ℕ → ℝ) (i : Pair β E) :=
  (common left width (P i) (D i 0)).length

def rank (P : Pair β E → σ → List (Entry β E)) (D : Pair β E → ℕ → ℝ)
    (e k : ℕ) (b : Pair β E × Piece) :=
  (pool left width (P b.1) (D b.1) e k).idxOf b.2

theorem used0_le (P : Pair β E → σ → List (Entry β E)) (D : Pair β E → ℕ → ℝ)
    (i : Pair β E) : used0 P D i ≤ cap P i := by
  rw [used0,common,pieces_count]
  exact Nat.succ_le_succ (cuts_count left width (P i))

theorem budget_eq (J : List (Pair β E)) (P : Pair β E → σ → List (Entry β E))
    (e k : ℕ) : budget J P e k = cutoff J (cap P) e k := by
  rw [cutoff_eq]
  rfl

theorem rank_iff (he : 0 < e) (hm : m ≤ k) :
    rank P D e k b < used0 P D b.1 + m*e ↔ b ∈ active P D e m := by
  obtain ⟨W,hw⟩ := pool_prefix left width (P b.1) (D b.1) e hm
  rw [rank,hw]
  have h : (pool left width (P b.1) (D b.1) e m).length = used0 P D b.1 + m*e := by
    rw [pool,List.length_append,(layers_spec (D b.1) he m).1]
    rfl
  rw [← h,early]
  rfl

theorem rank_unique (hb : b ∈ active P D e k) (hc : c ∈ active P D e k)
    (hi : b.1 = c.1) (he : rank P D e k b = rank P D e k c) : b = c := by
  rcases b with ⟨i,r⟩
  rcases c with ⟨j,t⟩
  change i = j at hi
  subst j
  exact Prod.ext rfl (index_eq hb hc he)

end
end Erdos366.GroupOrder
