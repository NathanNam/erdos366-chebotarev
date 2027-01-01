import LevelMirror

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

variable (T : Slots K M) (C : Clock K n) {r : ℕ} (hc : 2*n ≤ copies r)
  (j : ℕ) {g d : Aut K} (u v : Freq)

theorem seed_product (ha : axis T d = axis T g) :
    (∑ a : Axis T × Fin (n+1),
      ((batch T C hc j).delivered (.inl a) g u.val:ℝ) *
      (batch T C hc j).delivered (.inl a) d v.val) =
    (n+1:ℝ) * ((traceSpec u).base n:ℝ) * (traceSpec v).base n := by
  rw [Fintype.sum_prod_type]
  change (∑ c : Axis T, ∑ _i : Fin (n+1),
      ((place T (rep c)).requested (initial K hc) g u.val:ℝ) *
      (place T (rep c)).requested (initial K hc) d v.val) = _
  simp only [read_start,ha]
  rw [sum_eq_single (axis T g)]
  · simp only [ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  · intro c _ h
    simp [Ne.symm h]
  · simp

abbrev Row (n j : ℕ) := Fin (n+1) × Fin j × Bool

def flow (h : Aut K) (p q : Spec) :=
  ∑ w : Row n j, (C.phase h w.2.1.val w.2.2).drift w.1 p q

theorem one_mirror (hne : d ≠ g) (ha : axis T d = axis T g) (w : Row n j) :
    (∑ h : Aut K, (((batch T C hc j).delivered (.inr (h,w)) g u.val:ℝ) *
      (batch T C hc j).delivered (.inr (h,w)) d v.val -
      ((batch T C hc j).displaced (h,w) g u.val:ℝ) *
      (batch T C hc j).displaced (h,w) d v.val)) =
    (C.phase g w.2.1.val w.2.2).drift w.1 (traceSpec u) (traceSpec v) +
    (C.phase d w.2.1.val w.2.2).drift w.1 (traceSpec v) (traceSpec u) := by
  let D := fun h => C.phase h w.2.1.val w.2.2
  refine (sum_congr (s₁:=univ) (s₂:=univ) rfl fun h _ =>
    (D h).pair_change T u v w.1 hc hne ha h).trans ?_
  rw [sum_add_distrib]
  simp [D]

theorem product_formula (hne : d ≠ g) (ha : axis T d = axis T g) :
    (∑ s, ((batch T C hc j).delivered s g u.val:ℝ) *
      (batch T C hc j).delivered s d v.val) -
    (∑ w, ((batch T C hc j).displaced w g u.val:ℝ) *
      (batch T C hc j).displaced w d v.val) =
    (n+1:ℝ) * ((traceSpec u).base n:ℝ) * (traceSpec v).base n +
      (flow C j g (traceSpec u) (traceSpec v) + flow C j d (traceSpec v) (traceSpec u)) := by
  rw [Fintype.sum_sum_type,seed_product T C hc j u v ha,add_sub_assoc,← sum_sub_distrib]
  congr 1
  rw [Fintype.sum_prod_type,sum_comm,flow,flow,← sum_add_distrib]
  exact sum_congr rfl fun w _ => one_mirror T C hc j u v hne ha w

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms seed_product
#print axioms one_mirror
#print axioms product_formula
