import ExteriorControl

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}

variable [IsGalois ℚ K] (A : Station K M) (R : Request K cap)

def compatible := ∀ {g d : Aut K} {i j : Port} {u v : ℝ},
    A.hit i g u → A.hit j d v → Related g d → Station.Aligned R i g j d

theorem sink_control (hk : 0 < k) (hX : 192 ≤ X) (hr : compatible A R) :
    Control A cap (2*k) (fun t => A.state R k t X) (fun t => A.fresh R k t X) := by
  constructor
  · intro t ht g d i j u v hi hj hd
    exact A.core_loss R hk hX ht hi hj (hr hi hj hd)
  · intro t _ d v hv
    simp only [Station.state,Station.fresh,Pi.add_apply,Station.core_off hv,add_zero]
    exact Station.extn_mono (A:=A) (R.between hk (t+1)).1 X d v
  · intro t _ d v hv hd h
    simp only [Station.state,Station.fresh,Pi.add_apply,Station.core_off hv,
      A.quiet hd hv h,add_zero]
  · intro g d i u v hi hv
    have ha := A.mixed_loss R hk hX hi hv (show (0:ℝ) ≤ 1 by norm_num)
    simp only [one_mul] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (R.high i g).trans (R.bound i)) (by positivity))

theorem sink_bound (hk : 0 < k) (hX : 192 ≤ X) (hD : A.Supports D X)
    (hM : 385 ≤ (M:ℝ)) (hr : compatible A R) :
    (∑ t ∈ range (2*k), loss D (A.state R k t X) (A.fresh R k t X)) ≤ rate A cap :=
  (sink_control A R hk hX hr).total hD hM

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms sink_control
#print axioms sink_bound
