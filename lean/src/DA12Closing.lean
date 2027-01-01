import DA12Shift

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.SplitDigits Erdos366.BatchGate
open Erdos366.UniformStep Erdos366.RunFactors
variable {β E : Type} [Field E] [NumberField E] {H G : ℕ}

/-- Exact nominal data before solving the phase problem. A possibly
different ordering of the same filtered list is allowed for each pair. -/
def Tiles (x : Fin H → ℝ) (T : ℝ) (B : List (Raw H β E)) :=
  ∀ l g, ∃ (a : ℝ) (L : List (Raw H β E)), L.Perm (rawPieces B l g) ∧ Joins x T L a (a+T)

theorem tile_close {t x : Fin H → ℝ} {T ε : ℝ} {B : List (Raw H β E)}
    (phase : ∀ j, ∃ q : ℕ, |t j - (x j + q*T)| < ε/50)
    (tiles : Tiles x T B) (l : β) (g : Gal(E/ℚ)) :
    Completion T ε (B.map (shift t)) l g := by
  obtain ⟨a,L,perm,join⟩ := tiles l g
  refine ⟨a,L.map (shift t),?_,nominal_fit phase join⟩
  rw [shift_pieces]
  exact perm.map _

theorem full_used {T ε : ℝ} {R : List (Entry β E)} (ht : 0 < T)
    (complete : ∀ l g, Completion T ε R l g) (l : β) :
    used R l = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro g
  obtain ⟨a,L,perm,fit⟩ := complete l g
  have h : L ≠ [] := by
    intro he
    subst L
    change a+T = a at fit
    linarith only [ht,fit]
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil L h
  obtain ⟨h₁,h₂,h₃⟩ := piece_mem.mp (perm.mem_iff.mp hr)
  exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h₁,h₂⟩,h₃⟩

/-- The input for the completion multiplier is now derived from exact
nominal tilings and the common translations. -/
theorem install {V : ℝ} {p : ℕ} {t x : Fin H → ℝ} {B : List (Raw H β E)}
    (hp : p.Prime) (sp : Split E p) (v : Nonempty (PPlace E p))
    (le : log p ≤ V)
    (phase : ∀ j, ∃ q : ℕ, |t j - (x j + q*log p)| < pad G/50)
    (tiles : Tiles x (log p) B) :
    Closing G V p (B.map (shift t)) := by
  have c := tile_close phase tiles
  exact ⟨hp,sp,v,le,full_used (log_pos (by exact_mod_cast hp.one_lt)) c,c⟩

end
end Erdos366.Phases
