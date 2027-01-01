import ExteriorActive
import SupplySort

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}

variable {Z : ℕ} (A : Station K M) (R : Ask K Z)

def receives (t : ℕ) := if t = 0 then A.seed Z else A.middle R
def supplies (X : ℝ) (t : ℕ) := if t = 0 then A.extn R.H X else A.feed R X

theorem low_order {i : Port} {g : Aut K} (h : R.varies i.1 → R.high g = false) :
    R.L i + R.bump i g ≤ R.H i := by
  have hw : ¬ R.select i g := fun hw => Bool.false_ne_true ((h hw.1).symm.trans hw.2)
  rw [Ask.bump,ite_eq_right hw,add_zero]
  exact R.ordered i

theorem high_order {i : Port} {g : Aut K} (h : R.varies i.1 → R.high g = true) :
    R.H i ≤ R.L i + R.bump i g := by
  by_cases hv : R.varies i.1
  · rw [Ask.bump,ite_eq_left (show R.select i g from ⟨hv,h hv⟩)]
    exact (R.cap i).trans (Nat.le_add_left _ _)
  · rw [R.fixed i hv]
    exact Nat.le_add_right _ _

theorem reverse_order {a b c d : ℕ} (h : b ≤ a) (e : d ≤ c) :
    pairLoss a b c d = 0 := by
  unfold pairLoss
  rw [min_eq_right (by exact_mod_cast h),max_eq_left (by exact_mod_cast h),
    min_eq_right (by exact_mod_cast e),max_eq_left (by exact_mod_cast e),add_comm,sub_self]

variable [IsGalois ℚ K]

def Matched :=
  ∀ {g d : Aut K} {i j : Port} {u v : ℝ}, A.hit i g u → A.hit j d v → Related g d →
    R.varies i.1 → R.varies j.1 → R.high g = R.high d

theorem source_aligned (hX : 192 ≤ X) (hr : Matched A R) (t : ℕ)
    {g d : Aut K} {i j : Port} {u v : ℝ} (hi : A.hit i g u) (hj : A.hit j d v)
    (hd : Related g d) :
    pairLoss (receives A R t g u) (supplies A R X t g u)
      (receives A R t d v) (supplies A R X t d v) = 0 := by
  by_cases ht : t = 0
  · simp only [receives,supplies,ht,↓reduceIte,Station.seed,Station.core_on hi,Station.core_on hj,
      Station.extn_on hX hi,Station.extn_on hX hj]
    exact reverse_order (R.cap i) (R.cap j)
  simp only [receives,supplies,ht,↓reduceIte,Station.middle,Station.feed,
    Pi.add_apply,Station.core_on hi,Station.core_on hj,Station.extn_on hX hi,Station.extn_on hX hj]
  have hh : ∃ b, (R.varies i.1 → R.high g = b) ∧ (R.varies j.1 → R.high d = b) := by
    by_cases hv : R.varies i.1
    · exact ⟨R.high g,fun _ => rfl,fun h => (hr hi hj hd hv h).symm⟩
    · exact ⟨R.high d,fun h => (hv h).elim,fun _ => rfl⟩
  obtain ⟨b,hb,hb'⟩ := hh
  cases b
  · exact reverse_order (low_order R hb) (low_order R hb')
  · exact pairLoss_exterior (by exact_mod_cast high_order R hb)
      (by exact_mod_cast high_order R hb')

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms source_aligned
