import SK169General
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open GainLink.Packet GainLink NumberField Finset Interlace Station LiftChain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000

/-- The constant H is fixed before the symmetric degree is chosen. -/
theorem stages_mark (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}
    (T : Slots K M) (x y : K) (hy : y ≠ 0) (j k : ℕ) (hj : 0 < j) (hk : 0 < k) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ n : ℕ, Even n → 0 < n →
      Stage T x y (Dsource/6) H 5 4 1 j k n := by
  refine ⟨factorHS k (5*Module.finrank ℚ K*j) (Masked.factor K j),factor_ge _ _ _,?_⟩
  intro n he hn
  let σ : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨C⟩ := certify_mark T x y hy σ (canonical (Aut K)) he hn hj
  exact realized_stage he hn hj (C.toCompact.realizes hn hj
    (cofinal C hk (grade T he hj k) (minor_of_shape (shape T n j k))))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census.Pivot
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census.Pivot.stages_mark
