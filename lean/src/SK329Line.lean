import SK322End
import PivotActualLines

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
variable {M j k : ℕ} (T : Slots E M) (g h : Aut E)

theorem final329 {n j : ℕ} (hn : 0 < n) (he : Even n) (hj : 0 < j) :
    2*min (Interlace.mesh n j (j-1)) (n/2) < n := by
  have h : n/2*2 = n := by obtain ⟨a,ha⟩ := he; omega
  have hl : Interlace.mesh n j (j-1) < n/2 := by
    rw [Interlace.mesh,Nat.div_lt_iff_lt_mul (by omega : 0 < 2*j),← mul_assoc,h]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hn
  omega

omit [IsGalois ℚ E] in
theorem last329 (hn : 0 < n) (he : Even n) (hj : 0 < j) :
    let D := (Clock.all E n j).phase g (j-1) false
    D.need 0 ∧
    ∀ a : Port, a.1 = true → viewAt a = traceSpec two →
      D.pick 0 false false a ≤ n ∧ D.pick 0 false true a = 2*n := by
  have h := final329 hn he hj
  have hv : 2*(n/2)=n := by obtain ⟨a,ha⟩ := he; omega
  let D := (Clock.all E n j).phase g (j-1) false
  have hu : D.up = false := rfl
  have hrow : D.before.row (traceSpec two) 0 =
      n-2*min (Interlace.mesh n j (j-1)) (n/2) ∧
      D.after.row (traceSpec two) 0 = 0 ∧ D.guardAt (traceSpec two) = 2*n := by
    simp [D,Clock.phase,Clock.mid,Clock.all,Nat.sub_add_cancel hj,Interlace.mesh_end n j hj,
      two_spec,Window.row,Spec.clip,Spec.goal,Spec.bottom,Spec.ceiling,
      Spec.base,Orders.order,Orders.offset,Change.guardAt,hv]
    omega
  have hd : D.need 0 := ⟨two,by rw [hrow.1,hrow.2.1];omega⟩
  refine ⟨hd,?_⟩
  intro a ha he'
  change D.pick 0 false false a ≤ n ∧ D.pick 0 false true a = 2*n
  simp only [Change.pick,hd,ite_true,hu,ha,he',Change.line,Change.endAt,
    Bool.true_eq_false,Bool.false_eq_true,and_self,true_and,ite_false,hrow.1,hrow.2.2]
  exact ⟨Nat.sub_le ..,trivial⟩

omit [IsGalois ℚ E] in
theorem differ329 {c : ℕ} (A : Station E M) (R : Request E c) (hk : 0 < k)
    {X : ℝ} (hX : 192 ≤ X) {i : Port} (hg : A.hit i g 2) (hh : A.hit i h 2)
    (hy : R.y i g ≠ R.y i h) :
    ∃ t : Fin (2*k), t.val < k ∧
      A.rows R k (some t) X g 2 ≠ A.rows R k (some t) X h 2 := by
  by_contra! hf
  have hd (t : ℕ) (ht : t ∈ Finset.range (2*k)) :
      R.debit k t i g = R.debit k t i h := by
    by_cases he : k ≤ t
    · exact tail322 R hk he i g h
    have he' := hf ⟨t,Finset.mem_range.mp ht⟩ (lt_of_not_ge he)
    simp only [Station.rows,Option.elim,Station.emitted,Pi.add_apply,Station.fresh,
      Station.extn_on hX hg,Station.extn_on hX hh,Station.core_on hg,Station.core_on hh] at he'
    exact Nat.add_right_cancel he'
  have hs : (∑ t ∈ Finset.range (2*k), R.debit k t i g) =
      ∑ t ∈ Finset.range (2*k), R.debit k t i h := Finset.sum_congr rfl hd
  rw [R.paid hk,R.paid hk] at hs
  have hg' := (R.above i).trans (R.low i g)
  have hh' := (R.above i).trans (R.low i h)
  apply hy
  calc
    _ = R.y i g - R.b i + R.b i := (Nat.sub_add_cancel hg').symm
    _ = _ := by rw [hs,Nat.sub_add_cancel hh']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.final329
#print axioms Erdos366.Skeleton.Neutral.last329
#print axioms Erdos366.Skeleton.Neutral.differ329
