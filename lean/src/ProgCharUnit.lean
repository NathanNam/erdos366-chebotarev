import ProgCharBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

variable {q : ℕ}

theorem scale_valid (hm : M.Prime) (hq : ¬ M ∣ q) {b : ℕ} (hb : b ∈ Ico 1 M) :
    q*b%M ∈ Ico 1 M := by
  refine mem_Ico.mpr ⟨Nat.pos_of_ne_zero ?_,Nat.mod_lt _ hm.pos⟩
  exact fun h => (label_ok hb) ((hm.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h)).resolve_left hq)

theorem unit_coeff (hm : M.Prime) (χ : DirichletCharacter ℂ M)
    (hq : ¬ M ∣ q) (x : ℕ → ℝ) :
    coeff χ (fun b => column M q b x) = χ (q : ZMod M) * coeff χ x := by
  rw [coeff,coeff,← mul_div_assoc,mul_sum]
  congr 1
  symm
  apply sum_bij (fun b _ => q*b%M)
  · exact fun _ hb => scale_valid hm hq hb
  · intro a ha b hb he
    rw [← back_forward hm hq ha, he, back_forward hm hq hb]
  · exact fun b hb => ⟨back M q b,back_mem hm hq hb,forward_back hm hq hb⟩
  · intro b hb
    rw [column,ite_eq_right hq,back_forward hm hq hb,ZMod.natCast_mod,Nat.cast_mul,map_mul,
      mul_assoc]

theorem primitive_unit (hm : M.Prime) (χ : DirichletCharacter ℂ M) (hq : ¬ M ∣ q) :
    χ.primitiveCharacter (q : ZMod χ.conductor) = χ (q : ZMod M) := by
  have hc : q.Coprime M := (hm.coprime_iff_not_dvd.mpr hq).symm
  simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hc.isCoprime

theorem coeff_const_zero [NeZero M] (hm : M.Prime) (χ : DirichletCharacter ℂ M) (hn : χ ≠ 1)
    (c : ℝ) : coeff χ (fun _ => c) = 0 := by
  obtain ⟨u,hu⟩ := MulChar.ne_one_iff.mp hn
  let q := (u : ZMod M).val
  have he : (q : ZMod M) = u := ZMod.natCast_zmod_val _
  have hq : ¬ M ∣ q := by
    rw [← hm.coprime_iff_not_dvd,Nat.coprime_comm,← ZMod.isUnit_iff_coprime,he]
    exact u.isUnit
  have ht := unit_coeff hm χ hq (fun _ => c)
  simp only [column,ite_eq_right hq,he] at ht
  exact eq_zero_of_mul_eq_self_left hu ht.symm

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms scale_valid
#print axioms unit_coeff
#print axioms primitive_unit
#print axioms coeff_const_zero
