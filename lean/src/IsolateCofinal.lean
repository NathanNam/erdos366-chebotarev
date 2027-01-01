import IsolateApply

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
open Filter LiftChain
variable [IsGalois ℚ K] {x y ζ u : K} {k : ℕ} {T : Slots K M}

omit [IsGalois ℚ K] in
theorem cofinal (C : Certified T x y n j) (hk : 0 < k)
    (hg : GradeLift T n j k) (hm : MinorLift T n j k) :
    C.toCompact.Cofinal k := by
  let Y := fun l : ℕ => (l:ℝ) + 192
  have hY (l : ℕ) : 192 ≤ Y l := le_add_of_nonneg_left (by positivity)
  choose F hF using fun l => expanded C hk hg hm _ (hY l)
  refine ⟨Y,hk,hY,F,?_,fun l => ⟨l,le_rfl,hF l⟩⟩
  exact tendsto_atTop_mono (f:=fun l : ℕ => (l:ℝ))
    (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop

theorem realizes (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) (σ : K →+* ℂ)
    (he : Even n) (hn : 1 ≤ n) (hj : 0 < j) (hk : 0 < k)
    (hg : GradeLift T n j k) (hm : MinorLift T n j k) :
    Realizes T (1-u) (ζ-ζ^2*u)
      (factorHS k (5*Module.finrank ℚ K*j) (Masked.factor K j)) 1 j k n := by
  obtain ⟨C,_⟩ := certified T hz hu σ (canonical (Aut K)) he hn hj
  exact C.toCompact.realizes hn hj (cofinal C hk hg hm)

end Census
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.cofinal
#print axioms Census.realizes
