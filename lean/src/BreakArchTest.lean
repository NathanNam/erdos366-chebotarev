import BreakRefine

/-! Endpoint pairings are independent of the partition. Testing a
rightward jump recovers the step profile at the jump point. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

namespace Ends

def On (D : Mesh) (p : ℝ → ℝ) : Prop :=
  (∀ m, m < D.N → ∀ u ∈ Set.Ico (D.z m) (D.z (m+1)), p u = p (D.z m)) ∧
  (∀ u, 0 < u → u ∉ Set.Ico (D.z 0) (D.z D.N) → p u = 0)

def eval (D : Mesh) (p f : ℝ → ℝ) : ℝ :=
  ∑ m ∈ range D.N, p (D.z m) * (f (D.z (m+1)) - f (D.z m))

def jump (a u : ℝ) : ℝ := if a < u then 1 else 0

variable {D E : Mesh} {p : ℝ → ℝ}

theorem test (hp : On D p) {a : ℝ} (ha : 0 < a) : eval D p (jump a) = p a := by
  unfold eval
  have hdis (m : ℕ) (hm : m < D.N) (hn : a ∉ Set.Ico (D.z m) (D.z (m+1))) :
      p (D.z m) * (jump a (D.z (m+1)) - jump a (D.z m)) = 0 := by
    have hlt : D.z m < D.z (m+1) :=
      D.increasing hm.le hm (Nat.lt_succ_self _)
    have hh : a < D.z (m+1) ↔ a < D.z m :=
      ⟨fun h => lt_of_not_ge (fun h' => hn ⟨h',h⟩),fun h => h.trans hlt⟩
    simp [jump,hh]
  by_cases hx : a ∈ Set.Ico (D.z 0) (D.z D.N)
  · obtain ⟨m,hm,h⟩ := find_interval D.z hx.1 D.N hx.2
    rw [sum_eq_single_of_mem m (mem_range.mpr hm)]
    · rw [hp.1 m hm a h]
      simp [jump,h.2,not_lt.mpr h.1]
    · intro k hk hkm
      have hk' := mem_range.mp hk
      apply hdis k hk'
      intro he
      rcases hkm.lt_or_gt with lt | gt
      · exact (not_lt.mpr h.1) (he.2.trans_le (D.increasing.monotoneOn hk' hm.le lt))
      · exact (not_lt.mpr he.1) (h.2.trans_le (D.increasing.monotoneOn hm hk'.le gt))
  · rw [hp.2 a ha hx]
    refine sum_eq_zero fun m hm => hdis m (mem_range.mp hm) (fun h => hx ?_)
    have hm' := mem_range.mp hm
    exact ⟨(D.increasing.monotoneOn (Nat.zero_le _) hm'.le (Nat.zero_le m)).trans h.1,
      h.2.trans_le (D.increasing.monotoneOn hm' (show D.N ≤ D.N from le_rfl) hm')⟩

theorem isolate (s : Finset ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ ∀ u ∈ s, jump a u - jump t u = if t = u then 1 else 0 := by
  let r := insert (t/2) (s.filter (· < t))
  have hr : r.Nonempty := ⟨_,mem_insert_self _ _⟩
  let a := r.max' hr
  have hat : a < t := by
    rcases mem_insert.mp (show a ∈ r from max'_mem r hr) with h | h
    · rw [h]; linarith
    · exact (mem_filter.mp h).2
  refine ⟨a,lt_of_lt_of_le (half_pos ht) (le_max' r (t/2) (mem_insert_self _ _)),?_⟩
  intro u hu
  rcases lt_trichotomy t u with h | h | h
  · simp [jump,h,hat.trans h,h.ne]
  · subst u
    simp [jump,hat]
  · have hua : u ≤ a := le_max' r u (mem_insert_of_mem (mem_filter.mpr ⟨hu,h⟩))
    simp [jump,h.ne',not_lt.mpr hua,not_lt.mpr h.le]

end Ends

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail

#print axioms Ends.test
#print axioms Ends.isolate
