import DB12Bridge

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

theorem raw_join {P : List (Entry β E)} {U : List Piece} {d : ℝ → ℝ}
    {x : Fin H → ℝ} {T : ℝ} (j : Fin H) (a : Piece → Fin H)
    (i : Pair β E) {h : ℝ} (hh : 0 ≤ h)
    (fit : FitsOrder left width d P U 0 T) (pos : ∀ b ∈ U, 0 < span b)
    (candidate : x j = 0) (phase : ∀ b ∈ U, x (a b) = d b.1) :
    ∃ L, L.Perm (raw j a i h hh P U) ∧ Joins x T L 0 T := by
  obtain ⟨L,perm,ord⟩ := fit
  let f : Entry β E ⊕ Piece → Raw H β E :=
    Sum.elim (Prod.mk j) (fun b => (a b, filler i h hh b))
  refine ⟨L.map f,?_,join_image ord f ?_ ?_⟩
  · have hp := perm.map f
    simp only [stock,List.map_append,List.map_map,Function.comp_def,f,Sum.elim_inl,
      Sum.elim_inr] at hp
    exact hp
  · intro r hr
    rcases in_stock (perm.mem_iff.mp hr) with ⟨b,_,rfl⟩|⟨b,hb,rfl⟩
    · change x j + log b.lo = log b.lo
      rw [candidate,zero_add]
    · change x (a b) + log 1 = d b.1
      rw [phase b hb,log_one,add_zero]
  · intro r hr
    rcases in_stock (perm.mem_iff.mp hr) with ⟨b,_,rfl⟩|⟨b,hb,rfl⟩
    · rfl
    · exact filler_width i hh (pos b hb)

theorem raw_pair {P : List (Entry β E)} {U : List Piece} {j : Fin H}
    {a : Piece → Fin H} {i : Pair β E} {h : ℝ} {hh : 0 ≤ h}
    (ok : ∀ r ∈ P, (r.leaf,r.aut) = i) :
    ∀ r ∈ raw j a i h hh P U, (r.2.leaf,r.2.aut) = i := by
  intro r hr
  rcases List.mem_append.mp hr with m|m <;> obtain ⟨b,hb,rfl⟩ := List.mem_map.mp m
  · exact ok b hb
  · rfl

end
end Erdos366.CommonCuts
