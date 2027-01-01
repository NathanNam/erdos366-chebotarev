import L63End
import U68Term

namespace Erdos366.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366.Jet.L63 OAI.NumberTheory.Beal.Jets
variable {p : Nat.Primes} {F : Fontaine p} {S : Type} [CommRing S] {ι : F.A →+* S}

/-- The properties needed of a slot. Constructed below on the actual tensor ring. -/
structure Place {p : Nat.Primes} {F : Fontaine p} {S : Type} [CommRing S]
    (ι : F.A →+* S) where
  s : ℤ
  e : S →+* ℂ_[p]
  ξ : S
  incl : ∀ u, e (ι u) = evalA F s u
  bound : ∀ b, ‖e b‖ ≤ 1
  ker : ∀ b, e b = 0 ↔ ξ ∣ b
  reg : ξ ∈ nonZeroDivisors S

variable (A : Place (F := F) ι)

theorem at_zero : A.e A.ξ = 0 := (A.ker _).mpr (dvd_refl _)

theorem cut_ne {u : F.A} (hu : u ∈ F.T) (h : u ≠ 0) :
    A.e (ι u) ≠ 0 := by rw [A.incl]; exact eval_ne F A.s hu h

theorem cut_dvd {u v : F.A} (hu : u ∈ F.T) (hv : v ∈ F.T)
    (h : ‖A.e (ι u)‖ ≤ ‖A.e (ι v)‖) : ι v ∣ ι u := by
  rw [A.incl,A.incl] at h
  exact map_dvd ι (F.T_dvd hv hu (by
    by_cases hu0 : u = 0
    · simp [hu0]
    have hv0 : v ≠ 0 := by
      intro hv0
      rw [hv0,map_zero,norm_zero] at h
      exact (norm_pos_iff.mpr (eval_ne F A.s hu hu0)).not_ge h
    exact (ord_antitone (mt (F.T_zero_of hu) hu0) (mt (F.T_zero_of hv) hv0)).mpr
      ((eval_le F A.s hu hu0 hv hv0).mp h)))

theorem bound_of_dvd {u v : S} (h : v ∣ u) : ‖A.e u‖ ≤ ‖A.e v‖ := by
  obtain ⟨b,rfl⟩ := h
  rw [map_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (A.bound b)

theorem cut_lift (x : S) :
    ∃ u ∈ F.T, ∃ d : S, x = A.ξ*d + ι u ∧ A.e (ι u) = A.e x := by
  obtain ⟨u,hu,he⟩ := lift_value F A.s (A.e x) (A.bound x)
  rw [← A.incl] at he
  obtain ⟨d,hd⟩ := (A.ker (x - ι u)).mp (by rw [map_sub,he,sub_self])
  exact ⟨u,hu,d,sub_eq_iff_eq_add.mp hd,he⟩

/-- Cancel the target parameter modulo any cutoff with nonzero evaluation.
No local decomposition or regularity assumption on the cutoff is needed. -/
theorem cut_regular {t : S} (ht : A.e t ≠ 0) (x : S) (h : t ∣ A.ξ*x) :
    t ∣ x := by
  obtain ⟨b,hb⟩ := h
  have hz := congrArg A.e hb
  rw [map_mul,map_mul,at_zero,zero_mul] at hz
  obtain ⟨c,rfl⟩ := (A.ker b).mp ((mul_eq_zero.mp hz.symm).resolve_left ht)
  refine ⟨c,sub_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp A.reg) _ ?_)⟩
  rw [mul_comm,mul_sub,hb,mul_left_comm t,sub_self]

theorem pair_bound {x t : S} {a : ℕ}
    (h : x ∈ Ideal.span ({t,A.ξ^(a+1)} : Set S)) : ‖A.e x‖ ≤ ‖A.e t‖ := by
  obtain ⟨b,c,hc⟩ := Ideal.mem_span_pair.mp h
  rw [← hc,map_add,map_mul,map_mul,map_pow,at_zero,zero_pow (by omega),mul_zero,
    add_zero,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (A.bound _)

theorem binom_unit {j a : ℕ} (h : ¬ p.val ∣ j.choose a) :
    ‖(j.choose a : ℂ_[p])‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
    Padic.norm_natCast_eq_one_iff]
  exact p.prop.coprime_iff_not_dvd.mpr h

end
end Erdos366.Jets
