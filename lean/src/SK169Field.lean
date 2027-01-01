import LevelPermField
import OrientSlots
import EnergyEnd

/-! Cyclotomic slots over an arbitrary imaginary Galois base. The
stabilizer bound does not assume the two splitting fields are disjoint. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet GainLink NumberField Finset Reflection Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Take a nonzero defining polynomial, including the trivial extension. -/
theorem packetPolynomial (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :
    ∃ p : ℚ[X], p ≠ 0 ∧ IsSplittingField ℚ F p := by
  obtain ⟨p,hp⟩ := Normal.exists_isSplittingField ℚ F
  rcases eq_or_ne p 0 with rfl|h
  · refine ⟨1,one_ne_zero,?_,?_⟩
    · rw [Polynomial.map_one]
      exact Splits.one
    · rw [rootSet_one,← rootSet_zero (T := ℚ)]
      exact IsSplittingField.adjoin_rootSet F 0
  · exact ⟨p,h,hp⟩

/-- A rational automorphism fixing the root of unity is determined by its
restriction to the base. This is the arbitrary-polynomial form of the
restriction argument for the cover in LevelPermField. -/
theorem packetStabilizer {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    {p : ℚ[X]} [IsSplittingField ℚ F p] {M : ℕ}
    [IsSplittingField ℚ K (p * (X^M-1))] (e : F →ₐ[ℚ] K) (T : Slots K M) :
    (fixes T).card ≤ Module.finrank ℚ F := by
  let f : ↥(fixes T) → (F →ₐ[ℚ] K) := fun g => g.val.toAlgHom.comp e
  have hi : Function.Injective f := by
    intro g d h
    have hg : g.val T.root = T.root := (mem_filter.mp g.property).2
    have hd : d.val T.root = T.root := (mem_filter.mp d.property).2
    have he : g.val.toAlgHom = d.val.toAlgHom := by
      apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet K (p * (X^M-1)))
      intro x hx
      change g.val x = d.val x
      obtain ⟨hn,hz⟩ := mem_rootSet.mp hx
      rw [map_mul,mul_eq_zero] at hz
      rcases hz with h1|h1
      · have hr : x ∈ e.range := by
          rw [← IsSplittingField.adjoin_rootSet_eq_range F p e]
          exact Algebra.subset_adjoin (mem_rootSet.mpr ⟨left_ne_zero_of_mul hn,h1⟩)
        obtain ⟨y,rfl⟩ := hr
        exact DFunLike.congr_fun h y
      · have hw : x^M = 1 := by simpa [sub_eq_zero] using h1
        let : NeZero M := ⟨T.prime.ne_zero⟩
        obtain ⟨i,_,hi⟩ := T.orderM.eq_pow_of_pow_eq_one hw
        rw [←hi,map_pow,map_pow,hg,hd]
    apply Subtype.ext
    ext x
    exact DFunLike.congr_fun he x
  have hx := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α := ↥(fixes T)),Fintype.card_coe] at hx
  exact hx.trans (card_algHom_le_finrank ℚ F K)

/-- The actual auxiliary field and its slots, uniformly in the base. -/
theorem packetField (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (hi : Imaginary F) (M : ℕ) (hm : M.Prime) (hl : 385 ≤ M) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (_ : Algebra F K) (_ : IsScalarTower ℚ F K),
        Imaginary K ∧ ∃ T : Slots K M, (Reflection.fixes T).card ≤ Module.finrank ℚ F := by
  obtain ⟨p,hp,hf⟩ := packetPolynomial F
  let Q := p * (X^M-1)
  have hn : Q ≠ 0 := by
    refine mul_ne_zero hp ?_
    intro h
    have h0 := congrArg (eval (0:ℚ)) h
    simp [zero_pow hm.ne_zero] at h0
  let K := Q.SplittingField
  have hK : NumberField K := NumberField.of_module_finite ℚ K
  have hG : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  let e : F →ₐ[ℚ] K := IsSplittingField.lift F p
    ((IsSplittingField.splits K Q).of_dvd (Polynomial.map_ne_zero hn)
      (by unfold Q; rw [Polynomial.map_mul]; exact dvd_mul_right _ _))
  let : Algebra F K := e.toRingHom.toAlgebra
  have st : IsScalarTower ℚ F K := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  refine ⟨K,inferInstance,hK,hG,inferInstance,st,?_,?_⟩
  · intro φ h
    apply hi (φ.comp (algebraMap F K))
    apply ComplexEmbedding.isReal_iff.mpr
    ext x
    exact DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp h) (algebraMap F K x)
  let a : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let z := Complex.exp (2 * Real.pi * Complex.I / M)
  have hz : IsPrimitiveRoot z M := Complex.isPrimitiveRoot_exp M hm.ne_zero
  have he : z ∈ a.range := by
    rw [← IsSplittingField.adjoin_rootSet_eq_range K Q a]
    apply Algebra.subset_adjoin
    exact mem_rootSet.mpr ⟨hn, by simp [Q,hz.pow_eq_one]⟩
  obtain ⟨w,hw⟩ := he
  change a w = z at hw
  have hw' : IsPrimitiveRoot (a w) M := by rw [hw]; exact hz
  obtain ⟨T,_⟩ := slots_of_root (hw'.of_map_of_injective a.injective) hm (by omega)
  exact ⟨T,packetStabilizer (p := p) e T⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms packetPolynomial
#print axioms packetStabilizer
#print axioms packetField
