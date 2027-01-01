import AL21Branches

namespace Erdos366.SourceLists
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.TwoBlocks Erdos366.ManyBlocks
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.GraphLift Erdos366.Cells Erdos366.Bands
open Set MeasureTheory
variable {p : Nat.Primes} {E ι β γ : Type} [Field E] {k m n : ℕ}
variable {A : Family p β} (g : β → Fontaine.Branch p E) (q : β → ℕ) (F : Data p E m)
    (color : ℝ → γ) (C : Table A q γ E m) (r : Allocation A q γ)
    [Fintype β]

omit [Fintype β] in
theorem mem_band_iff (i : Cell A false γ) (u : ℝ) (hu : u ∈ piece color i)
    (s : ℤ) (a : Cell A false γ) (l : ℤ) :
    (p.val:ℝ)^s*u ∈ sourceBand p (piece color a) l ↔ a = i ∧ l = s := by
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨hl,hwu⟩ := unique_coordinates hw.1.1 hu.1.1 he
    subst w
    have ha : pattern A u = a.val := hw.1.2
    have hb : color u = a.color := hw.2
    exact ⟨cell_ext (ha.symm.trans hu.1.2) (hb.symm.trans hu.2),hl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨u,hu,rfl⟩

variable [Fintype γ]

theorem cell_count (i : Cell A false γ) (u : ℝ)
    (hu : u ∈ piece color i) (s : ℤ) (j : ℕ) :
    TwoBlocks.density q (fun a => testLast j (r a)) color true ((p.val:ℝ)^s*u) =
      ∑ z : Live q i, if z.val.val.1 = s then
        (if r i z = j then (countAt q i z:ℝ) else 0) else 0 := by
  unfold TwoBlocks.density
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · refine (cut_sum (fun z : Live q i => testLast j (r i) z = true)
      (fun z => (sourceBand p (piece color i) z.val.val.1).indicator
        (fun _ => (countAt q i z:ℝ)) ((p.val:ℝ)^s*u))).trans ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hs : z.val.val.1 = s <;>
      simp [testLast,Set.indicator,mem_band_iff color i u hu s,hs]
  · intro a _ ha
    refine Finset.sum_eq_zero fun z _ => Set.indicator_of_notMem ?_ _
    exact fun hz => ha ((mem_band_iff color i u hu s a _).mp hz).1
  · simp

end
end Erdos366.SourceLists

