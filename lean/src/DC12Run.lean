import DC12Indices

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

theorem run_width {g : ℕ} (hi : b ∈ active P D e (g+1))
    (lo : b ∉ active P D e g) : span b.2 = step (D b.1) e g := by
  change b.2 ∈ pool _ _ _ _ _ _ at hi
  rw [pool,layers,← List.append_assoc] at hi
  have new := (List.mem_append.mp hi).resolve_left lo
  exact (run_spec _ _ _).2.2 b.2 new

/-- Every numbered position in a later run is occupied by a real
piece of that run, of the right width. -/
theorem run_position (all : ∀ i, i ∈ J) (he : 0 < e) (a : Fin G)
    (i : Pair β E) (nd : (pool left width (P i) (D i) e k).Nodup)
    {g r : ℕ} (hg : g < k) (hr : r < e) :
    ∃ p : Piece, (i,p) ∈ active P D e (g+1) ∧ (i,p) ∉ active P D e g ∧
      span p = step (D i) e g ∧
      (slot J P D e k a (i,p)).val =
        a.rev.val * widthSlots G (budget J P e k) +
        (G^2 + (budget J P e g + offset (fun _ => e) i J + r)) := by
  let U := pool left width (P i) (D i) e k
  let q := used0 P D i + g*e + r
  have hq : q < used0 P D i + (g+1)*e := by
    rw [Nat.succ_mul]
    unfold q
    omega
  have h : q < U.length := by
    have le := Nat.mul_le_mul_right e hg
    have eq : U.length = used0 P D i + k*e := by
      unfold U
      rw [pool,List.length_append,(layers_spec (D i) he k).1]
      rfl
    rw [eq]
    exact hq.trans_le (Nat.add_le_add_left le _)
  let p := U[q]
  have eq : rank P D e k (i,p) = q := nd.idxOf_getElem q h
  have mem : (i,p) ∈ active P D e (g+1) := (rank_iff he hg).mp (by rw [eq];exact hq)
  have out : (i,p) ∉ active P D e g := by
    rw [← rank_iff he hg.le,eq]
    exact Nat.not_lt.mpr (Nat.le_add_right _ _)
  refine ⟨p,mem,out,run_width mem out,?_⟩
  rw [slot,mark_val a (inside all he (active_mono hg mem) G),pack,number_run J hr eq]

end
end Erdos366.GroupOrder
