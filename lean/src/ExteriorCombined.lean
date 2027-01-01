import ExteriorSource
import ExteriorSink

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}

variable [IsGalois ℚ K] {Z : ℕ} (A : Station K M) (R : Ask K Z)

theorem first_ok : compatible A R.first := by
  intro g d i j u v _ _ _
  exact Or.inl rfl

theorem second_ok (hr : Matched A R) : compatible A R.second := by
  intro g d i j u v hi hj hd
  by_cases h1 : R.varies i.1
  · by_cases h2 : R.varies j.1
    · have he := hr hi hj hd h1 h2
      simp only [Station.Aligned,Ask.second,he]
      cases R.high d <;> simp
    · exact Or.inr (Or.inl (by simp [Ask.second,Ask.top,h2]))
  · exact Or.inl (by simp [Ask.second,Ask.top,h1])

def sinkLoss (D : Mesh) (k : ℕ) (X : ℝ) (B : Request K cap) :=
  ∑ t ∈ range (2*k), loss D (A.state B k t X) (A.fresh B k t X)

def sourceLoss (D : Mesh) (k : ℕ) (X : ℝ) :=
    loss D (A.seed Z) (A.extn R.H X) + loss D (A.middle R) (A.feed R X) +
      sinkLoss A D k X R.first + sinkLoss A D k X R.second

theorem combined (hk : 0 < k) (hX : 192 ≤ X) (hD : A.Supports D X)
    (hM : 385 ≤ (M:ℝ)) (hr : Matched A R) :
    sourceLoss A R D k X ≤ 9 * rate A Z := by
  have h := add_le_add (add_le_add (source_bound A R hX hD hM hr)
    (sink_bound A R.first hk hX hD hM (first_ok A R)))
    (sink_bound A R.second hk hX hD hM (second_ok A R hr))
  refine h.trans_eq ?_
  simp only [rate,bound,Nat.cast_mul,Nat.cast_ofNat]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms first_ok
#print axioms second_ok
#print axioms combined
