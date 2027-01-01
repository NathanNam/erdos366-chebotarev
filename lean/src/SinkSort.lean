import SinkExtension
import SinkPath

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {k t : ℕ}

namespace Station
variable {cap : ℕ} (A : Station K M) (R : Request K cap) {X : ℝ}

def state (k t : ℕ) (X : ℝ) : Prof K :=
  A.extn R.b X + A.core (R.gap k t)

def fresh (k t : ℕ) (X : ℝ) : Prof K :=
  A.extn (R.next k (t+1)) X

def emitted (k t : ℕ) (X : ℝ) : Prof K :=
  A.core (R.debit k t) + A.fresh R k t X

theorem state_on (hk : 0 < k) (hX : 192 ≤ X) (t : ℕ) {i : Port} {g : Aut K} {u : ℝ}
    (hi : A.hit i g u) :
    A.state R k t X g u = min (R.y i g) (R.next k t i) := by
  simp only [state,Pi.add_apply,extn_on hX hi,core_on hi,Request.gap]
  exact Nat.add_sub_of_le (le_min ((R.above i).trans (R.low i g)) ((R.between hk t).1 i))

theorem starts (hk : 0 < k) (hX : 192 ≤ X) {i : Port} {g : Aut K} {u : ℝ}
    (hi : A.hit i g u) :
    A.state R k 0 X g u = R.y i g := by
  rw [A.state_on R hk hX 0 hi,Request.next,path_start hk (R.ordered i),min_eq_left (R.high i g)]

theorem ends (k : ℕ) (X : ℝ) : A.state R k (2*k) X = A.extn R.b X := by
  funext g u
  simp only [state,Pi.add_apply,core,R.last,ite_self,sum_const_zero,add_zero]

theorem compare_one (hk : 0 < k) (hX : 192 ≤ X) (ht : t < 2*k) (g : Aut K) (u : ℝ) :
    min (A.state R k t X g u) (A.fresh R k t X g u) = A.state R k (t+1) X g u ∧
    max (A.state R k t X g u) (A.fresh R k t X g u) = A.emitted R k t X g u := by
  by_cases hin : ∃ i, A.hit i g u
  · obtain ⟨i,hi⟩ := hin
    have ht' := (R.progress hk ht i g).1
    have hw := (R.above i).trans (R.low i g)
    have hx := (R.between hk (t+1)).1 i
    simp only [emitted,Pi.add_apply,core_on hi,A.state_on R hk hX t hi,
      A.state_on R hk hX (t+1) hi,fresh,extn_on hX hi,Request.debit,Request.gap]
    by_cases hy : R.y i g ≤ R.next k (t+1) i
    · rw [min_eq_left (hy.trans ht'),min_eq_left hy]
      omega
    · rw [min_eq_right (not_le.mp hy).le,Nat.sub_sub,Nat.add_sub_of_le hx]
      by_cases hy' : R.y i g ≤ R.next k t i
      · rw [min_eq_left hy']; omega
      · rw [min_eq_right (not_le.mp hy').le]; omega
  · push Not at hin
    have hm := extn_mono (A:=A) (R.between hk (t+1)).1 X g u
    simp only [emitted,state,fresh,Pi.add_apply,core_off hin,add_zero,zero_add,
      min_eq_left hm,max_eq_right hm,and_self]

theorem compare_rows [IsGalois ℚ K] (hk : 0 < k) (hX : 192 ≤ X) (ht : t < 2*k) :
    lower (A.state R k t X) (A.fresh R k t X) = A.state R k (t+1) X ∧
    upper (A.state R k t X) (A.fresh R k t X) = A.emitted R k t X :=
  ⟨funext fun g => funext fun u => (A.compare_one R hk hX ht g u).1,
    funext fun g => funext fun u => (A.compare_one R hk hX ht g u).2⟩

theorem total_excess (hk : 0 < k) (g : Aut K) (u : ℝ) :
    (∑ t ∈ range (2*k), A.core (R.debit k t) g u) =
      A.core (fun i g => R.y i g - R.b i) g u := by
  by_cases hin : ∃ i, A.hit i g u
  · obtain ⟨i,hi⟩ := hin
    simp only [core_on hi,R.paid hk]
  · push Not at hin
    simp only [core_off hin,sum_const_zero]

end Station

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.starts
#print axioms Station.ends
#print axioms Station.compare_rows
#print axioms Station.total_excess
