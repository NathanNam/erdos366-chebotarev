import U68Slot

namespace Erdos366.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366.Jet.L63 OAI.NumberTheory.Beal.Jets
variable {p : Nat.Primes} {F : Fontaine p} {S : Type} [CommRing S] {ι : F.A →+* S}

variable (A B : Place (F := F) ι)

theorem small_cut {u : F.A} (hu : u ∈ F.T) (h : ‖B.e (ι u)‖ < 1) :
    ‖A.e (ι u)‖ < 1 := by
  by_contra! hn
  have h1 : ‖A.e (ι (1:F.A))‖ ≤ ‖A.e (ι u)‖ := by simpa using hn
  have h2 := bound_of_dvd B (cut_dvd A F.T.one_mem hu h1)
  simp only [map_one,norm_one] at h2
  exact h.not_ge h2

theorem small_transport {d : S} (hc : ‖A.e B.ξ‖ < 1) (hd : ‖B.e d‖ < 1) :
    ‖A.e d‖ < 1 := by
  obtain ⟨v,hv,b,hb,he⟩ := cut_lift B d
  rw [hb,map_add,map_mul]
  apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
  refine max_lt ?_ (small_cut A B hv (he ▸ hd))
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (A.bound _)).trans_lt hc

/-- A bracket lifting one parameter at the opposite slot realizes
the reverse contact as well. Both kernels enter the proof. -/
theorem reverse_contact {u : F.A} (hu : u ∈ F.T)
    (he : B.e (ι u) = B.e A.ξ) : ‖A.e (ι u)‖ = ‖A.e B.ξ‖ := by
  obtain ⟨v,hv,b,_,hvb⟩ := cut_lift A B.ξ
  have hd : A.ξ ∣ ι v - B.ξ := (A.ker _).mp (by rw [map_sub,hvb,sub_self])
  have hf := bound_of_dvd B hd
  rw [map_sub,at_zero,sub_zero,← he] at hf
  refine le_antisymm ?_ ?_
  · have hr : B.ξ ∣ ι u - A.ξ := (B.ker _).mp (by rw [map_sub,he,sub_self])
    simpa only [map_sub,at_zero,sub_zero] using bound_of_dvd A hr
  · rw [← hvb]
    exact bound_of_dvd A (cut_dvd B hv hu hf)

/-- Evaluating the coefficient at the target suffices. We avoid
choosing an inverse on each local factor. -/
theorem slope_unit {u : F.A} {d : S} (hu : u ∈ F.T)
    (h : A.ξ = B.ξ*d + ι u) (he : B.e (ι u) = B.e A.ξ)
    (hne : B.e A.ξ ≠ 0) (hc : ‖B.e A.ξ‖ < 1) : ‖B.e d‖ = 1 := by
  have hr := reverse_contact A B hu he
  have h0 : u ≠ 0 := by
    intro hz
    rw [hz,map_zero,map_zero] at he
    exact hne he.symm
  have hp : 0 < ‖A.e B.ξ‖ := hr ▸ norm_pos_iff.mpr (cut_ne A hu h0)
  have ht : ‖A.e B.ξ‖ < 1 := by
    rw [← hr]
    apply small_cut A B hu
    rwa [he]
  apply le_antisymm (B.bound _)
  by_contra! hn
  have hs := small_transport A B ht hn
  have hm := congrArg A.e h
  rw [at_zero,map_add,map_mul] at hm
  have hz := eq_neg_of_add_eq_zero_left hm.symm
  have hh := congrArg norm hz
  rw [norm_mul,norm_neg,hr] at hh
  exact (mul_lt_of_lt_one_right hp hs).ne hh

end
end Erdos366.Jets
