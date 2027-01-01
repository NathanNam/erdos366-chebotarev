import SupplySort

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K] {M Z k t : ℕ} {X : ℝ}

def runSource (s h l : ℕ) (xs ys : List ℕ) : ℕ × List ℕ :=
  (min (min s h) l, sinkResidue (max s h) xs ++ sinkResidue (max (min s h) l) ys)

theorem runSource_zero (h l : ℕ) (xs ys : List ℕ) :
    runSource 0 h l xs ys = exteriorSource h l xs ys := rfl

namespace Station
variable (A : Station K M) (R : Ask K Z)

def freshTape {cap : ℕ} (B : Request K cap) (k : ℕ) (X : ℝ) (g : Aut K) (u : ℝ) :=
  (List.range' 0 (2*k)).map (fun t => A.fresh B k t X g u)

def exitTape {cap : ℕ} (B : Request K cap) (k : ℕ) (X : ℝ) (g : Aut K) (u : ℝ) :=
  A.extn B.b X g u :: (List.range' 0 (2*k)).map (fun t => A.emitted B k t X g u)

theorem source_outputs (hk : 0 < k) (hX : 192 ≤ X) (g : Aut K) (u : ℝ) :
    runSource (A.seed Z g u) (A.extn R.H X g u) (A.feed R X g u)
        (A.freshTape R.first k X g u) (A.freshTape R.second k X g u) =
      (A.requested R g u, A.exitTape R.first k X g u ++ A.exitTape R.second k X g u) := by
  have ha := A.begin_pair R hk hX g u
  have hb := A.end_pair R hk hX g u
  simp only [runSource,ha,hb,freshTape,exitTape,A.outputs _ hk hX]

theorem source_exterior (hk : 0 < k) (hX : 192 ≤ X) {g : Aut K} {u : ℝ}
    (hu : ∀ i, ¬ A.hit i g u) :
    runSource (A.seed Z g u) (A.extn R.H X g u) (A.feed R X g u)
        (A.freshTape R.first k X g u) (A.freshTape R.second k X g u) =
      (0, (A.extn R.H X g u :: A.freshTape R.first k X g u) ++
        (A.extn R.L X g u :: A.freshTape R.second k X g u)) := by
  have h (b : Request K (2*Z)) : A.exitTape b k X g u =
      A.extn b.b X g u :: A.freshTape b k X g u := by
    simp only [exitTape,emitted,Pi.add_apply,core_off hu,zero_add,freshTape]
  rw [A.source_outputs R hk hX,A.requested_off R hu,h,h]
  rfl
end Station

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms runSource_zero
#print axioms Station.source_outputs
#print axioms Station.source_exterior
