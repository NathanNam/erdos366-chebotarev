import U68Contact

namespace Erdos366.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366.Jet.L63 OAI.NumberTheory.Beal.Jets
variable {p : Nat.Primes} {F : Fontaine p} {S : Type} [CommRing S] {ι : F.A →+* S}
variable (A B : Place (F := F) ι)

variable {a j : ℕ}

/-- Extraction at a weakened cutoff t. -/
theorem power_obstruction {u : F.A} {d t : S} (ha : a < j)
    (hbin : ¬ p.val ∣ j.choose a) (he : A.ξ = B.ξ*d + ι u)
    (hd : ‖B.e d‖ = 1) (ht : B.e t ≠ 0)
    (hl : t ∣ (ι u)^(j-a+1))
    (h : A.ξ^j ∈ Ideal.span ({t,B.ξ^(a+1)} : Set S)) :
    ‖B.e (ι u)‖^(j-a) ≤ ‖B.e t‖ := by
  rw [he] at h
  have hr := reduce_layer (cut_regular B ht) (isolated ha.le hl h)
  rw [← pow_one B.ξ] at hr
  have hh := pair_bound B (a := 0) hr
  rw [map_mul,map_mul,map_pow,map_pow,map_natCast,norm_mul,norm_mul,
    norm_pow,norm_pow,binom_unit hbin,hd,one_pow,one_mul,mul_one] at hh
  exact hh

theorem power_sharp {v : F.A} (hv : v ∈ F.T) (hv0 : v ≠ 0) (ha : a < j)
    (hbin : ¬ p.val ∣ j.choose a)
    (h : A.ξ^j ∈ Ideal.span ({ι v,B.ξ^(a+1)} : Set S)) :
    ‖B.e A.ξ‖^(j-a) ≤ ‖B.e (ι v)‖ := by
  by_cases hn : B.e A.ξ = 0
  · rw [hn,norm_zero,zero_pow (by omega)]
    exact norm_nonneg _
  rcases (B.bound A.ξ).eq_or_lt with heq|hc
  · have hr := pair_bound B h
    rwa [map_pow,norm_pow,heq,one_pow,← one_pow (j-a),← heq] at hr
  obtain ⟨u,hu,d,he,he'⟩ := cut_lift B A.ξ
  have hd := slope_unit A B hu he he' hn hc
  rw [← he']
  let n := j-a+1
  rcases le_total ‖B.e (ι (u^n))‖ ‖B.e (ι v)‖ with hle|hle
  · have hdiv := cut_dvd B (F.T.pow_mem hu n) hv hle
    rw [map_pow] at hdiv
    exact power_obstruction A B ha hbin he hd (cut_ne B hv hv0) hdiv h
  · have hdiv := cut_dvd B hv (F.T.pow_mem hu n) hle
    rw [map_pow] at hdiv
    have hn' : B.e ((ι u)^n) ≠ 0 := by
      rw [map_pow,he']
      exact pow_ne_zero _ hn
    have hmem : A.ξ^j ∈ Ideal.span ({(ι u)^n,B.ξ^(a+1)} : Set S) := by
      obtain ⟨b,c,hbc⟩ := Ideal.mem_span_pair.mp h
      obtain ⟨w,hw⟩ := hdiv
      exact Ideal.mem_span_pair.mpr ⟨b*w,c,by rw [← hbc,hw]; ring⟩
    have hab := power_obstruction A B ha hbin he hd hn' (dvd_refl _) hmem
    rw [map_pow,norm_pow,he',show n = j-a+1 from rfl,pow_succ] at hab
    exact False.elim ((mul_lt_of_lt_one_right (pow_pos (norm_pos_iff.mpr hn) _) hc).not_ge hab)

theorem power_supply {v : F.A} (hv : v ∈ F.T) (ha : a < j)
    (h : ‖B.e A.ξ‖^(j-a) ≤ ‖B.e (ι v)‖) :
    A.ξ^j ∈ Ideal.span ({ι v,B.ξ^(a+1)} : Set S) := by
  obtain ⟨u,hu,d,he,he'⟩ := cut_lift B A.ξ
  have hl : ‖B.e (ι (u^(j-a)))‖ ≤ ‖B.e (ι v)‖ := by
    rwa [map_pow,map_pow,norm_pow,he']
  have ht := cut_dvd B (F.T.pow_mem hu _) hv hl
  rw [map_pow] at ht
  exact transfer_sufficient ha.le ((B.ker _).mp (by rw [map_sub,he',sub_self])) ht

end
end Erdos366.Jets
