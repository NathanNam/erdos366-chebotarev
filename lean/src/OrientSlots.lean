import CarryEnd

/-! The cyclotomic slot labelling is realizable in every enlarged
splitting field used by the carry route, at every prime M > 193. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet NumberField Polynomial Read366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

/-- Every primitive power is conjugate to the chosen root over ℚ. -/
theorem primitive_conjugate {w : K} (hw : IsPrimitiveRoot w M) (hm : M.Prime)
    {j : ℕ} (hj : 0 < j) (hjm : j < M) :
    ∃ g : Aut K, g w = w ^ j := by
  have hc : j.Coprime M :=
    (hm.coprime_iff_not_dvd.mpr (fun h => hjm.not_ge (Nat.le_of_dvd hj h))).symm
  apply minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic w)
  rw [← cyclotomic_eq_minpoly_rat hw hm.pos,
    cyclotomic_eq_minpoly_rat (hw.pow_of_coprime j hc) hm.pos]
  exact minpoly.aeval _ _

theorem slots_of_root {w : K} (hw : IsPrimitiveRoot w M) (hm : M.Prime)
    (hl : 193 < M) : ∃ T : Slots K M, T.root = w := by
  let : NeZero M := ⟨hm.ne_zero⟩
  have hex (g : Aut K) : ∃ i < M, w ^ i = g w :=
    hw.eq_pow_of_pow_eq_one (by rw [← map_pow,hw.pow_eq_one,map_one])
  choose label lt act using hex
  have pos (g : Aut K) : 0 < label g := by
    by_contra! h
    have ht := act g
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at ht
    exact hw.ne_one hm.one_lt (g.injective (ht.symm.trans (map_one g).symm))
  have onto (j : ℕ) (hj : 0 < j) (hjm : j < M) : ∃ g, label g = j := by
    obtain ⟨g,hg⟩ := primitive_conjugate hw hm hj hjm
    exact ⟨g,hw.pow_inj (lt g) hjm ((act g).trans hg)⟩
  exact ⟨⟨hm,hl,w,hw,label,pos,lt,fun g => (act g).symm,onto⟩,rfl⟩

theorem enlarged_ne_zero (A : ℤ) (hm : 0 < M) : enlarged A M ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval (0:ℚ)) h
  norm_num [enlarged,coverQ,coverPoly,zero_pow hm.ne',map_ofNat] at he

omit [IsGalois ℚ K] in
theorem enlarged_root {A : ℤ} (hm : 0 < M)
    (hf : IsSplittingField ℚ K (enlarged A M)) :
    ∃ w : K, IsPrimitiveRoot w M := by
  let e : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let z := Complex.exp (2 * Real.pi * Complex.I / M)
  have hz : IsPrimitiveRoot z M := Complex.isPrimitiveRoot_exp M hm.ne'
  have he : z ∈ e.range := by
    rw [← IsSplittingField.adjoin_rootSet_eq_range K (enlarged A M) e]
    apply Algebra.subset_adjoin
    exact mem_rootSet.mpr ⟨enlarged_ne_zero A hm, by simp [enlarged,hz.pow_eq_one]⟩
  obtain ⟨w,hw⟩ := he
  change e w = z at hw
  have hw' : IsPrimitiveRoot (e w) M := by rw [hw]; exact hz
  exact ⟨w,hw'.of_map_of_injective e.injective⟩

theorem slots_of_enlarged {A : ℤ} (hm : M.Prime) (hl : 193 < M)
    (hf : IsSplittingField ℚ K (enlarged A M)) :
    Nonempty (Slots K M) := by
  obtain ⟨w,hw⟩ := enlarged_root hm.pos hf
  obtain ⟨T,_⟩ := slots_of_root hw hm hl
  exact ⟨T⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms primitive_conjugate
#print axioms slots_of_root
#print axioms enlarged_ne_zero
#print axioms enlarged_root
#print axioms slots_of_enlarged
