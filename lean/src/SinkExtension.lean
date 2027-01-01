import SinkSides

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {k t : ℕ}

namespace Station
variable (A : Station K M)

def hit (i : Port) (g : Aut K) (u : ℝ) :=
  A.side g i.1 ∧ u ∈ Set.Ico (grid.z i.2.val) (grid.z (i.2.val+1))

def core (q : Port → Aut K → ℕ) : Prof K :=
  fun g u => ∑ i, if A.hit i g u then q i g else 0

def extn (q : Port → ℕ) (X : ℝ) : Prof K :=
  fun g u => ∑ i, q i * A.T.wave (A.pulse i) X g u

variable {A} {i j : Port} {g : Aut K} {u : ℝ}

theorem interval_unique {i j : ℕ} (hi : i < grid.N) (hj : j < grid.N)
    (ha : u ∈ Set.Ico (grid.z i) (grid.z (i+1))) (hb : u ∈ Set.Ico (grid.z j) (grid.z (j+1))) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (ha.2.not_ge ((grid.increasing.monotoneOn hi hj.le h).trans hb.1))
  · exact h
  · exact False.elim (hb.2.not_ge ((grid.increasing.monotoneOn hj hi.le h).trans ha.1))

theorem hit_unique (hi : A.hit i g u) (hj : A.hit j g u) : i = j :=
  Prod.ext (A.side_eq g hi.1 hj.1) (Fin.ext (interval_unique i.2.isLt j.2.isLt hi.2 hj.2))

theorem core_on (hi : A.hit i g u) (q : Port → Aut K → ℕ) : A.core q g u = q i g := by
  rw [core,sum_eq_single i,ite_eq_left hi]
  · exact fun j _ hn => ite_eq_right (fun hj => hn (hit_unique hj hi))
  · simp

theorem core_off (h : ∀ i, ¬ A.hit i g u) (q : Port → Aut K → ℕ) : A.core q g u = 0 :=
  sum_eq_zero (fun i _ => ite_eq_right (h i))

theorem extn_on {X : ℝ} (hX : 192 ≤ X) (hi : A.hit i g u) (q : Port → ℕ) :
    A.extn q X g u = q i := by
  have hu : u ∈ Set.Ico 0 192 :=
    ⟨(grid_pos _).le.trans hi.2.1,hi.2.2.trans_le (A.pulse i).upper⟩
  rw [extn,sum_eq_single i,A.wave_on hX hu g i.1 hi.1,
    ite_eq_left (And.intro rfl hi.2),mul_one]
  · intro j _ hn
    have he : ¬ (i.1 = j.1 ∧ u ∈ Set.Ico (grid.z j.2.val) (grid.z (j.2.val+1))) := by
      intro he
      exact hn (hit_unique (i:=j) ⟨he.1 ▸ hi.1,he.2⟩ hi)
    rw [A.wave_on hX hu g i.1 hi.1,ite_eq_right he,mul_zero]
  · simp

theorem extn_mono {q r : Port → ℕ} (h : q ≤ r) (X : ℝ) :
    A.extn q X ≤ A.extn r X :=
  fun _ _ => sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h i)

theorem core_step (A : Station K M) (q : Port → Aut K → ℕ) : grid.Step (A.core q) := by
  refine ⟨grid.positive,grid.increasing,?_,?_⟩
  · intro g m hm u hu
    have hz : grid.z m ∈ Set.Ico (grid.z m) (grid.z (m+1)) :=
      ⟨le_rfl,grid.increasing hm.le hm (by omega)⟩
    unfold core
    refine sum_congr rfl (fun i _ => ?_)
    have he : A.hit i g u ↔ A.hit i g (grid.z m) := by
      constructor
      · intro hi
        have hmi := interval_unique hm i.2.isLt hu hi.2
        exact ⟨hi.1,by rw [← hmi]; exact hz⟩
      · intro hi
        have hmi := interval_unique hm i.2.isLt hz hi.2
        exact ⟨hi.1,by rw [← hmi]; exact hu⟩
    simp only [he]
  · intro g u _ hu
    apply core_off
    intro i h
    have hr : i.2.val+1 ≤ grid.N := i.2.isLt
    exact hu ⟨(grid.increasing.monotoneOn (Nat.zero_le _) (Nat.le_of_lt hr) (Nat.zero_le _)).trans
      h.2.1,h.2.2.trans_le (grid.increasing.monotoneOn hr (le_refl grid.N) hr)⟩

theorem core_zero (A : Station K M) (q : Port → Aut K → ℕ) (g : Aut K) (u : ℝ) (hu : u ≤ 0) :
    A.core q g u = 0 := core_off (fun _ h => (grid_pos _).not_ge (h.2.1.trans hu)) q

end Station

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.core_on
#print axioms Station.extn_on
#print axioms Station.core_step
