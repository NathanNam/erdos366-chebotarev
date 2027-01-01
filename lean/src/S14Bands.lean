import S14BandsCut

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Filter MeasureTheory
open OAI.NumberTheory.Beal.Profile

variable {q x : ℝ} {i j : ℤ} {f : ℝ → ℝ} {b : Set ℝ}

theorem idx_bound (hq : 1 < q) {y : ℝ} (hxy : x ≤ y)
    (hi : x ∈ Ico (q^i) (q^(i+1 : ℤ))) (hj : y ∈ Ico (q^j) (q^(j+1 : ℤ))) :
    i ≤ j := by
  have := (zpow_lt_zpow_iff_right₀ hq).mp ((hi.1.trans hxy).trans_lt hj.2)
  omega

theorem piece_unique (hq : 1 < q)
    (hi : x ∈ Ico (q^i) (q^(i+1 : ℤ))) (hj : x ∈ Ico (q^j) (q^(j+1 : ℤ))) :
    i = j :=
  le_antisymm (idx_bound hq le_rfl hi hj) (idx_bound hq le_rfl hj hi)

theorem band_cover (hq : 1 < q) (hb : IsBand b) :
    ∃ S : Finset ℤ, S.Nonempty ∧ ∀ x ∈ b, ∃ i ∈ S, x ∈ Ico (q^i) (q^(i+1 : ℤ)) := by
  obtain ⟨l,u,hl,hu,hb'⟩ := hb.compactRange
  obtain ⟨i,hi⟩ := exists_mem_Ico_zpow hl hq
  obtain ⟨j,hj⟩ := exists_mem_Ico_zpow (hl.trans hu) hq
  refine ⟨Finset.Icc i j, ⟨i, Finset.mem_Icc.mpr ⟨le_rfl,idx_bound hq hu.le hi hj⟩⟩, ?_⟩
  intro x hx
  obtain ⟨k,hk⟩ := exists_mem_Ico_zpow (hb.pos hx) hq
  exact ⟨k,Finset.mem_Icc.mpr ⟨idx_bound hq (hb' hx).1 hi hk, idx_bound hq (hb' hx).2 hk hj⟩,hk⟩

theorem bands (hq : 1 < q) (hb : IsBand b) :
    ∃ S : Finset ℤ, ∀ f, Window 0 f → (∀ᵐ x ∂logHaar, x ∉ b → f x = 0) →
      (∀ᵐ x ∂logHaar, f x = ∑ i ∈ S, piece q i f x) ∧
        (∫ x, f x ∂logHaar) = ∑ i ∈ S, ∫ x, slice q i f x ∂logHaar := by
  obtain ⟨S,_,hS⟩ := band_cover hq hb
  refine ⟨S, ?_⟩
  intro f hf hs
  have he : f =ᵐ[logHaar] fun x => ∑ i ∈ S, piece q i f x := by
    filter_upwards [hs] with x hx
    by_cases h : x ∈ b
    · obtain ⟨i,hi,hx'⟩ := hS x h
      rw [Finset.sum_eq_single_of_mem i hi, piece, indicator_of_mem hx']
      intro j _ hji
      exact indicator_of_notMem (fun hj => hji (piece_unique hq hj hx')) _
    · simp [piece,Set.indicator,hx h]
  refine ⟨he, ?_⟩
  have hint (i : ℤ) (_ : i ∈ S) : Integrable (piece q i f) logHaar := by
    simpa using (piece_window hq i hf).logIntegrable
  rw [integral_congr_ae he, integral_finsetSum _ hint]
  exact Finset.sum_congr rfl fun i _ => (slice_area hq i f).symm

end
end Erdos366.Sep
