import ProgCount

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M B A : ℕ}

theorem tally_reindex (hm : M.Prime) (d : Pulse M) (f : ℕ → ℝ) :
    (∑ a ∈ Ico 1 M, f (residue d a)) = ∑ j ∈ Ico 1 M, f j := by
  have hc : M.Coprime d.a :=
    hm.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt d.positive d.below)
  have hi : Set.InjOn (residue d) ↑(Ico 1 M) := by
    intro a ha b hb he
    exact (Nat.ModEq.cancel_left_of_coprime (a:=a) (b:=b) (c:=d.a) hc he).eq_of_lt_of_lt
      (mem_Ico.mp ha).2 (mem_Ico.mp hb).2
  have hu : (Ico 1 M).image (residue d) ⊆ Ico 1 M := by
    intro j hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact mem_Ico.mpr (count_index hm d hb)
  have he := eq_of_subset_of_card_le hu (card_image_of_injOn hi).ge
  have h := Finset.sum_image (f := f) hi
  rw [he] at h
  exact h.symm

theorem tally_prefix_sum (hm : M.Prime) (d : Pulse M) (n : ℕ) :
    (∑ a ∈ Ico 1 M, tally M (residue d a) 0 n) = (n:ℝ) - ((n/M:ℕ):ℝ) := by
  have hf : ((Ioc 0 n).filter fun x => x%M ∈ Ico 1 M) =
      ((Ioc 0 n).filter fun x => ¬ M ∣ x) := by
    ext x
    rw [mem_filter,mem_filter,mem_Ico,and_iff_left (Nat.mod_lt x hm.pos)]
    exact and_congr_right fun _ => Nat.pos_iff_ne_zero.trans (not_congr Nat.dvd_iff_mod_eq_zero).symm
  have hc := card_filter_add_card_filter_not (s:=Ioc 0 n) (fun x => M ∣ x)
  rw [Nat.Ioc_filter_dvd_card_eq_div,Nat.card_Ioc,Nat.sub_zero] at hc
  have he : ((n/M:ℕ):ℝ) + (((Ioc 0 n).filter fun x => ¬ M ∣ x).card:ℝ) = n := by
    exact_mod_cast hc
  rw [tally_reindex hm d (fun j => tally M j 0 n)]
  simp only [tally,segment, ← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter (Ioc 0 n) (Ico 1 M) (fun x => x%M),hf]
  linarith only [he]

theorem tally_avg (hm : M.Prime) (d : Pulse M) (hl : B ≤ A) :
    avg M (fun a => tally M (residue d a) B A) =
      (((A:ℝ)-B) - (((A/M : ℕ):ℝ)-((B/M : ℕ):ℝ))) / ((M:ℝ)-1) := by
  simp_rw [avg,tally_difference hl,sum_sub_distrib,tally_prefix_sum hm d]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms tally_reindex
#print axioms tally_prefix_sum
#print axioms tally_avg
