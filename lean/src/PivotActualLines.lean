import PivotActualTwo
import PivotChainBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 2700
variable {K : Type} [Field K] [NumberField K] {M Z : ℕ} {X : ℝ}

open Census.Pivot
variable (T : Slots K M) (g : Aut K)

def mainIx : Supply T 2 1 := .inl (axis T g,0)
def mover (g : Aut K) : Move K 2 1 := (g,0,0,false)
def sideIx : Supply T 2 1 := .inr (mover g)
def inputs (X : ℝ) := fun p =>
  ((fixedBatch T 2 1).sheet (k:=1) Nat.zero_lt_one).sourceOrders X p g 2
def given := fun i => (fixedBatch T 2 1).delivered i g 2
def target := finalOrders (fixedBatch T 2 1).displaced 2 g 2

theorem main_ask :
    let W := fixedBatch T 2 1
    let i := mainIx T g
    ∃ a, (W.source i).hit a g 2 ∧ (W.ask i).H a = 2 ∧
      (W.ask i).L a = 2 ∧ (W.ask i).high g = false := by
  obtain ⟨a,ha⟩ := hit_two ((axis_on T (axis T g) g).mpr rfl)
  have hv : (viewAt a).base 2 = 2 := by rw [view_eq (u:=two) ha,two_spec]; rfl
  exact ⟨a,ha,hv,hv,rfl⟩

theorem side_ask :
    let W := fixedBatch T 2 1
    let i := sideIx T g
    ∃ a, (W.source i).hit a g 2 ∧ (W.ask i).H a = 4 ∧
      (W.ask i).L a = 0 ∧ (W.ask i).high g = false := by
  obtain ⟨a,ha⟩ := hit_two (A:=place T g) (g:=g) ⟨true,center T g⟩
  have hb : a.1 = true := (place T g).side_eq g ha.1 (center T g)
  have hu : (dropWindow g).up = false := rfl
  let D := dropWindow g
  let R := D.ask 0 (dyad_bounds (2*2)).2.1 g true
  change ∃ i, (place T g).hit i g 2 ∧ R.H i = 4 ∧ R.L i = 0 ∧ R.high g = false
  refine ⟨a,ha,?_⟩
  simp only [R,D,Change.ask,Change.pick,drop_needed,hu,hb,view_eq (u:=two) ha,
    Bool.true_eq_false,true_and,ite_false,ite_true,and_self,Change.line,Change.endAt,
    (change_two g).2.1,(change_two g).2.2]

theorem moved :
    (fixedBatch T 2 1).displaced (mover g) g 2 = 2 := by
  change (place T g).requested ((dropWindow g).ask 0 (dyad_bounds (2*2)).2.1 g false) g two.val = 2
  rw [Change.own,ite_eq_left (drop_needed g)]
  exact (change_two g).1

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
#print axioms main_ask
#print axioms side_ask
#print axioms moved
