import AA19Cell

namespace Erdos366.SourceLists
open Erdos366.Cells Set MeasureTheory
set_option autoImplicit false
variable {p : Nat.Primes} {β γ ι : Type} (A : Family p β)

theorem representative (c : ℝ → γ) :
    ∃ pick : Cell A false γ → ℝ, ∀ i,
      pick i ∈ base p ∧ pattern A (pick i) = i.val ∧
      ((piece c i).Nonempty → pick i ∈ piece c i) := by
  classical
  refine Classical.axiomOfChoice (β := fun _ : Cell A false γ => ℝ)
    (r := fun i u => u ∈ base p ∧ pattern A u = i.val ∧
      ((piece c i).Nonempty → u ∈ piece c i)) ?_
  intro i
  by_cases h : (piece c i).Nonempty
  · obtain ⟨u,hu⟩ := h
    exact ⟨u,hu.1.1,hu.1.2,fun _ => hu⟩
  · rcases i.hit with ⟨u,hu,hp⟩|⟨hf,_⟩
    · exact ⟨u,hu,hp,fun hh => (h hh).elim⟩
    · cases hf

/-- A common measurable refinement for a finite set of shifted readings.
At every point of a nonempty piece, all shifted labels match the sample. -/
theorem refine_steps [Finite ι] (s : ι → ℤ) (d : ι → ℝ → γ)
    (hd : ∀ j y, MeasurableSet {x | d j x = y}) :
    ∃ (c : ℝ → ι → γ) (pick : Cell A false (ι → γ) → ℝ),
      (∀ y, MeasurableSet {u | c u = y}) ∧
      ∀ i, pick i ∈ base p ∧ pattern A (pick i) = i.val ∧
        ((piece c i).Nonempty → pick i ∈ piece c i) ∧
        ∀ u ∈ piece c i, ∀ j,
          d j ((p.val:ℝ)^s j * u) = d j ((p.val:ℝ)^s j * pick i) := by
  let c (u : ℝ) (j : ι) := d j ((p.val:ℝ)^s j * u)
  obtain ⟨pick,hp⟩ := representative A c
  refine ⟨c,pick,?_,?_⟩
  · intro y
    have he : {u | c u = y} = ⋂ j, {u | c u j = y j} := by
      ext u
      simp only [mem_ofPred_eq,mem_iInter,funext_iff]
    rw [he]
    apply MeasurableSet.iInter
    intro j
    exact (hd j (y j)).preimage (measurable_const.mul measurable_id)
  · intro i
    obtain ⟨hu,hpatt,hi⟩ := hp i
    refine ⟨hu,hpatt,hi,?_⟩
    intro u hx j
    have h1 : c u = i.color := hx.2
    have h2 : c (pick i) = i.color := (hi ⟨u,hx⟩).2
    exact congrFun (h1.trans h2.symm) j

end Erdos366.SourceLists
