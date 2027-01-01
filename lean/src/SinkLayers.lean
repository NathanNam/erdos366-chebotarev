import SinkExtension
import SinkRamp

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {k t : ℕ}

namespace Station
variable (A : Station K M)

/-- Binary compact layers with any chosen capacity, including zero. -/
def levels (q : Port → Aut K → ℕ) (b : ℕ) (j : Fin b) : Bits K :=
  ⟨fun g u => j.val < A.core q g u, by
    refine ⟨⟨grid.positive,grid.increasing,?_,?_⟩,?_⟩
    · intro g i hi u hu
      have he := (A.core_step q).on_cell g i hi u hu
      simp [bit,he]
    · intro g u hu hn
      simp [bit,(A.core_step q).off_grid g u hu hn]
    · intro g u hu
      simp [A.core_zero q g u hu]⟩

theorem stack_levels (q : Port → Aut K → ℕ) (b : ℕ) (hq : ∀ i g, q i g ≤ b) :
    stack (A.levels q b) = A.core q := by
  funext g u
  have hb : A.core q g u ≤ b := by
    by_cases he : ∃ i, A.hit i g u
    · obtain ⟨i,hi⟩ := he
      rw [core_on hi]
      exact hq i g
    · push Not at he
      rw [core_off he]; exact Nat.zero_le _
  apply Eq.trans _ (Diagonal.marked_count hb)
  simp only [stack, Finset.sum_apply]
  refine sum_congr rfl (fun j _ => ?_)
  by_cases h : j.val < A.core q g u <;> simp [bit,levels,h]

/-- One carry for each unit of each prescribed order. -/
def list (q : Port → ℕ) (cap : ℕ) (i : Port × Fin cap) : Option (Pulse M) :=
  if i.2.val < q i.1 then some (A.pulse i.1) else none

theorem sum_list (q : Port → ℕ) (cap : ℕ) (hq : ∀ i, q i ≤ cap) (X : ℝ) :
    (∑ j, A.T.fill (A.list q cap j) X) = A.extn q X := by
  funext g u
  simp only [Finset.sum_apply,extn]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => ?_)
  have he := congrArg (· * A.T.wave (A.pulse i) X g u) (Diagonal.marked_count (hq i))
  rw [sum_mul] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl (fun j _ => ?_)
  by_cases h : j.val < q i <;> simp [list,h,Slots.fill]

theorem list_step {D : Mesh} {X : ℝ} (h : ∀ i, D.Step (A.T.wave (A.pulse i) X))
    (q : Port → ℕ) (cap : ℕ) (i : Port × Fin cap) :
    D.Step (A.T.fill (A.list q cap i) X) := by
  unfold list
  split
  · exact h i.1
  · exact stepNil D

end Station

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.stack_levels
#print axioms Station.sum_list
#print axioms Station.list_step
