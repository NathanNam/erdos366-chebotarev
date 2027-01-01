import LevelDrift

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

def rawFlow (p q : Spec) (n j : ℕ) : ℝ :=
  ∑ t : Fin j, ∑ i : Fin (n+1),
    let L := Interlace.mesh n j t.val
    let H := Interlace.mesh n j (t.val+1)
    ((p.clip n L H i:ℝ) - p.clip n L L i)*q.bottom n L +
      ((p.clip n H H i:ℝ) - p.clip n L H i)*q.ceiling n H

theorem flow_eq (p q : Spec) (n : ℕ) (hj : 0 < j) (g : Aut K) :
    flow (Clock.all K n j) j g p q = rawFlow p q n j := by
  unfold flow rawFlow
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => ?_
  have h1 := Clock.round_at (n:=n) hj (Nat.le_of_lt t.isLt) g
  have h2 := Clock.round_at (n:=n) hj (show t.val+1 ≤ j from t.isLt) g
  rw [Fintype.sum_bool]
  simp only [Clock.phase,Change.drift,Change.guardAt,Window.row,Clock.mid,ite_true,
    Bool.false_eq_true,ite_false,h1.1,h1.2,h2.1,h2.2]

theorem pair_from_rows [IsGalois ℚ K] (T : Slots K M) (n : ℕ) (hj : 0 < j)
    (φ : K →+* ℂ) (g : Aut K) (u v : Freq) :
    (∑ i, ((fixedBatch T n j).delivered i g u.val:ℝ) *
      (fixedBatch T n j).delivered i (partner φ g) v.val) -
    (∑ w, ((fixedBatch T n j).displaced w g u.val:ℝ) *
      (fixedBatch T n j).displaced w (partner φ g) v.val) =
    (n+1:ℝ) * ((traceSpec u).base n:ℝ) * (traceSpec v).base n +
      (rawFlow (traceSpec u) (traceSpec v) n j + rawFlow (traceSpec v) (traceSpec u) n j) := by
  obtain ⟨ha,hn⟩ := mirror_axis T φ g
  unfold fixedBatch
  rw [product_formula T (Clock.all K n j) (dyad_bounds (2*n)).2.1 j u v hn ha,
    flow_eq _ _ n hj,flow_eq _ _ n hj]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms flow_eq
#print axioms pair_from_rows
