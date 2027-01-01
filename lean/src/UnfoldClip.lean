import UnfoldSupport

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

omit [IsGalois ℚ K] in
theorem kernel_clip (p : Nat.Primes) (δ : ℝ) (hx : D.Step x) (hy : D.Step y)
    (r : ℕ) (hr : r ≤ D.M) :
    (∫ w in Set.Ico (D.z 0) ((p.val:ℝ)^(D.M-r)*D.z 0),
      kernel M p δ (samples T x) (samples T y) r w / w^2) =
    (∫ w in Set.Ico (D.z 0) (D.z D.N/(p.val:ℝ)^r),
      kernel M p δ (samples T x) (samples T y) r w / w^2) := by
  let f (w : ℝ) := kernel M p δ (samples T x) (samples T y) r w / w^2
  let I := Set.Ico (D.z 0) (D.z D.N/(p.val:ℝ)^r)
  let J := Set.Ico (D.z 0) ((p.val:ℝ)^(D.M-r)*D.z 0)
  have sub : I ⊆ J := Set.Ico_subset_Ico_right (mesh_covers D p hr)
  have eq : Set.EqOn f (I.indicator f) J := by
    intro w hw
    by_cases h : w ∈ I
    · exact (Set.indicator_of_mem h f).symm
    · rw [Set.indicator_of_notMem h]
      exact (congrArg (· / w^2) (kernel_off T p δ r hx hy (D.positive.trans_le hw.1) h)).trans
        (zero_div _)
  rw [setIntegral_congr_fun measurableSet_Ico eq,setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_self_of_subset_right sub]

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.kernel_clip
