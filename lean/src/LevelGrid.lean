import LevelAxis

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

def viewAt (i : Port) := traceSpec ⟨grid.z i.2,grid_pos _⟩

theorem view_eq {A : Station K M} {g : Aut K} {i : Port} {u : Freq}
    (h : A.hit i g u.val) : viewAt i = traceSpec u :=
  (grid_same g i.2 i.2.isLt _ h.2 u.property).symm

theorem missed {A : Station K M} {g : Aut K} {u : Freq}
    (hc : ∃ b, A.side g b) (h : ∀ i, ¬ A.hit i g u.val) : traceSpec u = quiet := by
  apply grid_off g u.val u.property
  intro hu
  obtain ⟨b,hb⟩ := hc
  suffices ∀ l ≤ grid.N, u.val < grid.z l → False from this _ le_rfl hu.2
  intro l
  induction l with
  | zero => exact fun _ hl => (not_lt_of_ge hu.1) hl
  | succ l ih =>
    intro hl hv
    by_cases ha : u.val < grid.z l
    · exact ih (by omega) ha
    · exact h (b,⟨l,hl⟩) ⟨hb,le_of_not_gt ha,hv⟩

theorem base_le (u : Freq) (n : ℕ) : (traceSpec u).base n ≤ 2*n := by
  have h := (Trace.cut_bounds 192 u.val).2
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ (show (Trace.cut 192 u.val).toNat ≤ 2 by omega)

theorem top_le (u : Freq) {h : ℕ} (hh : h ≤ n/2) :
    (traceSpec u).ceiling n h ≤ 2*n := by
  by_cases hz : orderAt (1/u.val) = 0
  · simpa only [Spec.ceiling,show (traceSpec u).b = 0 from hz,zero_mul,add_zero] using base_le u n
  have hm := (Trace.order_support u.property).mp hz
  have ht := Trace.cut_eq_one (X:=192) (by norm_num) hm.1 hm.2
  have hn := (traceSpec u).nonnegative n _ hh
  have he : (traceSpec u).base n = n := by simp [Spec.base,traceSpec,ht]
  unfold Spec.ceiling
  omega

variable (T : Slots K M)
def initial (K : Type) [Field K] [NumberField K] {n : ℕ} (hc : 2*n ≤ Z) : Ask K Z where
  H i := (viewAt i).base n
  L i := (viewAt i).base n
  high _ := false
  ordered := le_rfl
  cap i := (base_le ⟨grid.z i.2,grid_pos _⟩ n).trans hc

theorem read_start (c : Axis T) (hc : 2*n ≤ Z) (g : Aut K) (u : Freq) :
    (place T (rep c)).requested (initial K hc) g u.val =
      if axis T g = c then (traceSpec u).base n else 0 := by
  unfold requested
  by_cases hw : ∃ i, (place T (rep c)).hit i g u.val
  · obtain ⟨i,hi⟩ := hw
    rw [core_on hi,ite_eq_left ((axis_on T c g).mp ⟨i.1,hi.1⟩)]
    change (viewAt i).base n = _
    rw [view_eq (u:=u) hi]
  · push Not at hw
    rw [core_off hw]
    split
    · next h => rw [missed (u:=u) ((axis_on T c g).mpr h) hw]; simp [Interlace.quiet,Spec.base]
    · rfl

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms view_eq
#print axioms missed
#print axioms top_le
#print axioms read_start
