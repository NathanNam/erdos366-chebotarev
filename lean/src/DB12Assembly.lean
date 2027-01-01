import DB12Raw

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
open NumberField
open Erdos366.RegisterGate Erdos366.Phases
open Erdos366.UniformStep (width Fits)
variable {β E : Type} [Field E] [NumberField E] {H : ℕ}

variable {B : Pair β E → List (Raw H β E)}

theorem select_one {i : Pair β E} {A : List (Raw H β E)}
    (ok : ∀ r ∈ A, (r.2.leaf,r.2.aut) = i) (u : Pair β E) :
    rawPieces A u.1 u.2 = if u = i then A else [] := by
  induction A with
  | nil => simp [rawPieces]
  | cons r rs ih =>
    have eq := ok r List.mem_cons_self
    have tail := ih (fun v hv => ok v (List.mem_cons_of_mem _ hv))
    have test : (r.2.leaf = u.1 ∧ r.2.aut = u.2) ↔ u = i := by
      rw [← Prod.mk.injEq, Prod.mk.eta,eq,eq_comm]
    unfold rawPieces at tail ⊢
    rw [List.filter_cons,tail]
    simp only [decide_eq_true_eq,test]
    by_cases e : u = i <;> simp [e]

theorem select_all (ok : ∀ i, ∀ r ∈ B i, (r.2.leaf,r.2.aut) = i)
    {J : List (Pair β E)} (nodup : J.Nodup) (u : Pair β E) :
    rawPieces (J.flatMap B) u.1 u.2 = if u ∈ J then B u else [] := by
  induction J with
  | nil => simp [rawPieces]
  | cons i js ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nodup
    rw [List.flatMap_cons,rawPieces,List.filter_append]
    change rawPieces (B i) u.1 u.2 ++ rawPieces (js.flatMap B) u.1 u.2 = _
    rw [select_one (ok i),ih nd]
    by_cases e : u = i
    · subst u
      simp [ne]
    · simp [e]

theorem assemble {J : List (Pair β E)} (nodup : J.Nodup) (all : ∀ i, i ∈ J)
    {x : Fin H → ℝ} {T : ℝ} (ok : ∀ i, ∀ r ∈ B i, (r.2.leaf,r.2.aut) = i)
    (tiled : ∀ i, ∃ L, L.Perm (B i) ∧ Joins x T L 0 T) :
    Tiles x T (J.flatMap B) := by
  intro l g
  obtain ⟨L,p,j⟩ := tiled (l,g)
  have e := select_all ok nodup (l,g)
  rw [ite_eq_left (all _)] at e
  refine ⟨0,L,?_,by simpa only [zero_add] using j⟩
  rw [show rawPieces (J.flatMap B) l g = B (l,g) from e]
  exact p

end
end Erdos366.CommonCuts
