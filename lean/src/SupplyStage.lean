import SupplyRate

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K] {M Z k t : ℕ} {X : ℝ}

variable [IsGalois ℚ K] {T : Slots K M}
  {n j m a z : ℕ} {x y : K} {C B H : ℝ}

/-- One degree. All scalar orders and marks will be computed from requests.
No incoming packet table or residue estimate is a parameter. -/
def Stage (T : Slots K M) (x y : K) (C H : ℝ) (a z m j k n : ℕ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (r : ℕ)
    (W : Batch T I J (copies r)) (Y : ℕ → ℝ)
    (hk : 0 < k) (hr : 0 < r) (hp : 1 ≤ Fintype.card (Incoming I J k))
    (hY : ∀ l, 192 ≤ Y l) (F : ∀ l, W.Layout hk (Y l) x y n),
    copies r ≤ z*n ∧ Fintype.card I + Fintype.card J ≤ a*Module.finrank ℚ K*j*(n+1) ∧
    Sink.Exterior.Legal W ∧ Tendsto Y atTop atTop ∧
    W.coreCost n ≤ Batch.coreRate C j n * cubic K n ∧
    (∀ N : ℕ, ∃ l ≥ N, Approximable (W.sequence hk hr hp hY F l) H m)

def totalRate (C : ℝ) (a z : ℕ) := C + Sink.Exterior.charge (26^26) z * a

theorem stage_family {A : ℤ} (hf : Polynomial.IsSplittingField ℚ K (enlarged A M))
    (hm : 385 ≤ (M:ℝ)) (h : Reflection.SidePairs T)
    (hn : 0 < n) (hz : 1 ≤ z) (hc : 0 ≤ C)
    (hb : 0 ≤ B) (hs : ∀ {L : Type} [Fintype L] (b : L → Bits K),
      grid.value (stack b) ≤ B * (Fintype.card L:ℝ)^2)
    (hw : Stage T x y C H a z m j k n) :
    CarryFamily T x y (totalRate C a z) ((6*(a:ℝ))*(B*(2*(z:ℝ))^2)) H
      (14*k*a*Module.finrank ℚ K*j) (6113*z) z m j k n := by
  obtain ⟨I,J,fi,fj,r,W,Y,hk,hr,hp,hY,F,ht,ha,hu,hy,he,hap⟩ := hw
  refine W.family hk hr hp hY F hn hz ht ha h hy hb hs hap ?_
  intro ε hε
  refine Eventually.of_forall fun l => ?_
  have hh := W.from_grid hk hr hp (hY l) (F l) hu hm (Sink.Exterior.fixes_bound T hf)
    ht hn ha hc he
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le)
    (by unfold cubic; positivity))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms stage_family
