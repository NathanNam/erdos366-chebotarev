import DC12Indices
import DC12Locality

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

def entries (J : List (Pair β E)) (P : Pair β E → σ → List (Entry β E))
    (D : Pair β E → ℕ → ℝ) (e k : ℕ) (n : σ → ℕ) (a : Fin G)
    (j : Fin (G^2)) (s : σ) (h : Pair β E → ℝ) (hh : ∀ i, 0 ≤ h i) :=
  J.flatMap (block P D e n (slot J P D e k a) (candidate (budget J P e k) a j) s h hh)

theorem entry_cases {r : Raw (size G (budget J P e k)) β E}
    (hr : r ∈ entries J P D e k n a j s h hh) :
    r.1 = candidate (budget J P e k) a j ∨
      ∃ b ∈ active P D e (n s), r.1 = slot J P D e k a b := by
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hr
  rcases List.mem_append.mp mem with m|m <;> obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
  · exact Or.inl rfl
  · exact Or.inr ⟨(i,p),hp,rfl⟩

theorem owner_entry {r : Raw (size G (budget J P e k)) β E}
    (hr : r ∈ entries J P D e k n a j s h hh) :
    owner G (budget J P e k) r.1 = a := by
  rcases entry_cases hr with eq|⟨p,_,eq⟩
  · rw [eq,candidate,owner_mark]
  · rw [eq,slot,owner_mark]

theorem entries_blank (empty : ∀ i, P i s = []) (j' : Fin (G^2)) :
    entries J P D e k n a j s h hh = entries J P D e k n a j' s h hh := by
  unfold entries
  exact congrArg (fun f => J.flatMap f) (blank empty _ _ h hh)

end
end Erdos366.GroupOrder
