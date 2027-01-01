import DB12Cuts
import DB12Weave

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

variable {α σ : Type} [Fintype σ] {lo w : α → ℝ} {P : σ → List α} {C : ℝ}

/-- A concrete list of common widths, with a single variable tail. -/
def common (lo w : α → ℝ) (P : σ → List α) (R : ℝ) :=
  pieces R 0 (cuts lo w P)

theorem fit_bounds {U : List Piece} {Q : List α} {d : ℝ → ℝ} {R : ℝ}
    (fit : FitsOrder lo w d Q U 0 R)
    (pq : ∀ r ∈ Q, 0 < w r) (pu : ∀ b ∈ U, 0 < span b) :
    ∀ b ∈ U, 0 ≤ d b.1 ∧ d b.1 + span b ≤ R := by
  obtain ⟨L,perm,e⟩ := fit
  have h : ∀ i ∈ L, 0 < lengthOf w i := by
    intro i hi
    have m := perm.mem_iff.mp hi
    rw [stock,List.mem_append] at m
    rcases m with a|a <;> obtain ⟨r,hr,rfl⟩ := List.mem_map.mp a
    · exact pq r hr
    · exact pu r hr
  intro b hb
  apply (exact_bounds e h).2 (Sum.inr b)
  exact perm.mem_iff.mpr (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b,hb,rfl⟩)))

theorem symbol_fit (ok : ∀ s, Pattern lo w C (P s)) (R : ℝ) (s : σ) :
    FitsOrder lo w (dest lo w 0 (P s)) (P s) (common lo w P R) 0
      (R+total w (P s)) := by
  have h := weave (R:=R) (z:=0) (u:=0)
    (show Apart lo w (0+0) (P s) from by simpa using (ok s).1)
    (cuts_order ok).1 (covered lo w P s) (d:=dest lo w 0 (P s)) (fun _ _ => rfl)
  simpa only [common,add_zero] using h

/-- All symbols use the very same filler list. The piece count and
positive lower width are uniform in the first period R. The arrangement
for each symbol is an exact permutation of pattern and filler entries. -/
theorem shared (hc : 0 ≤ C) (ok : ∀ s, Pattern lo w C (P s)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, C+1 < R →
      let U := common lo w P R
      U.Nodup ∧ U.length ≤ (∑ s, (P s).length)+1 ∧ total span U = R ∧
      (∀ b ∈ U, δ ≤ span b ∧ span b ≤ R) ∧
      ∀ s, let d := dest lo w 0 (P s)
           FitsOrder lo w d (P s) U 0 (R+total w (P s)) ∧
           ∀ b ∈ U, 0 ≤ d b.1 ∧ d b.1 + span b ≤ R+total w (P s) := by
  obtain ⟨ord,top⟩ := cuts_order ok
  obtain ⟨δ,hδ,bounds⟩ := clearance ord hc top
  refine ⟨δ,hδ,fun R large => ?_⟩
  dsimp only [common]
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply List.Nodup.of_map (f:=Prod.fst)
    rw [pieces_starts]
    exact ord.imp (fun h => ne_of_lt h)
  · rw [pieces_count]
    exact Nat.succ_le_succ (cuts_count lo w P)
  · rw [pieces_total,sub_zero]
  · intro b hb
    obtain ⟨a,c,d⟩ := bounds R large b hb
    exact ⟨d,by unfold span;linarith only [a,c]⟩
  · intro s
    have fit := symbol_fit ok R s
    exact ⟨fit,fit_bounds fit (fun r hr => ((ok s).2 r hr).2.1)
      (fun b hb => hδ.trans_le (bounds R large b hb).2.2)⟩

end
end Erdos366.CommonCuts
