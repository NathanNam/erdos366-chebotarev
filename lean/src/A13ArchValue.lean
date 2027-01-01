import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
import OAI.NumberTheory.Transcendence.Arith.Place.Value

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K A : Type} [Field K] [NumberField K] [Field A]
    {H : ColdPrice A} {i : K →+* A} {t : ℝ} {v : FinPlace K}

/-- Restrict any sample to any number field embedded in A, even one
unrelated to the original base K. The rational residue prime and exponent
are forced by the sample's normalization on K. -/
theorem sample_restrict {E : Type} [Field E] [NumberField E]
    (p : H.Sample i t v) (j : E →+* A) :
    ∃ u : PPlace E v.resPrime.val, ∀ y : E, p.av (j y) = u.val.abv y ^ t := by
  let w := p.av.comp j.injective
  have hu : IsNonarchimedean w := by
    intro x y
    change p.av (j (x + y)) ≤ _
    rw [map_add]
    exact p.price.ultra _ _
  have ht : t ≠ 0 := by
    intro hz
    have h := p.av_map 0
    simp [hz] at h
  have hp : w v.resPrime.val = v.abv v.resPrime.val ^ t := by
    change p.av (j _) = _
    rw [map_natCast, ← map_natCast i, p.av_map]
  have hn : w v.resPrime.val ≠ 1 := by
    rw [hp]
    intro h
    apply ht
    exact (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
        (h.trans (Real.rpow_zero _).symm)
  obtain ⟨u,he⟩ := FinPlace.exists_equiv hu
    ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, hn⟩
  obtain ⟨r,_,hr⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp he
  have e : u.resPrime.val = v.resPrime.val := by
    by_contra h
    have h1 : u.abv v.resPrime.val = 1 := by
      simpa using (u.abv_eq_one_iff (v.resPrime.val : 𝓞 E)).mpr
        (mt (u.prime_mem_iff _ v.resPrime.property).mp h)
    apply hn
    exact (congrFun hr _).symm.trans (by simp [h1])
  have hv : u.abv v.resPrime.val = v.abv v.resPrime.val := by
    rw [v.abv_resPrime, ← e, u.abv_resPrime]
  have hrt : r = t := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [← hp, ← hv]
    exact congrFun hr _
  subst r
  exact ⟨⟨u,e⟩,fun y => (congrFun hr y).symm⟩

end
end Erdos366.Prices.Laws
