import SinkCluster

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {k t : ℕ}

namespace Station
variable {cap : ℕ} (A : Station K M) (R : Request K cap) {X : ℝ}

theorem quiet {g : Aut K} (hg : cluster A.w A.T.root g)
    {u : ℝ} (hu : ∀ i, ¬ A.hit i g u) (hu' : u < (M:ℝ)-1)
    (q : Port → ℕ) (X : ℝ) : A.extn q X g u = 0 := by
  obtain ⟨b,hb⟩ := (A.selected g).mp hg
  apply sum_eq_zero
  intro i _
  suffices A.T.wave (A.pulse i) X g u = 0 from by rw [this,mul_zero]
  by_cases hx : u ∈ Set.Ico 1 X
  · have hm : (2:ℝ) < M := by exact_mod_cast (show 2 < M by have := A.T.large; omega)
    rw [Slots.wave,truncated_core _ g hm (A.T.bounds _ g).1 (A.T.bounds _ g).2
      (A.pulse i).lower (A.pulse i).width (zero_le_one.trans hx.1) hu' hx.2, A.index_eq]
    apply ite_eq_right
    intro ha
    by_cases he : b = i.1
    · apply hu i
      refine ⟨he ▸ hb,?_⟩
      have hj : (if i.1 then A.tag g else M - A.tag g) = 1 := by
        unfold side at hb
        rw [←he,hb]
        have := A.T.large
        cases b <;> simp
        omega
      rw [hj,Nat.cast_one,one_mul,one_mul] at ha
      exact ha
    · have hj : (if i.1 then A.tag g else M - A.tag g) = M - 1 := by
        unfold side at hb
        rw [hb]
        cases b <;> cases h : i.1 <;> simp_all only [Bool.false_eq_true,not_true_eq_false,
          ite_false,ite_true,not_false_eq_true]
      rw [hj,Nat.cast_sub A.T.prime.one_lt.le,Nat.cast_one] at ha
      exact hu'.not_ge ((le_mul_of_one_le_right (by linarith) (A.pulse i).lower).trans ha.1)
  · rw [Slots.wave,truncatedAt,ite_eq_right hx]
end Station
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.quiet
