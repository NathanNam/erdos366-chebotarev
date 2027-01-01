import SK347End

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station Finset
set_option maxHeartbeats 1200000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)

abbrev Site352 (M : ℕ) := {a : Fin M // 0 < a.val}
abbrev Code352 (M : ℕ) := (Site352 M → Port → Bool × Fin 2) × Fin 3 × Fin 3

def makeSite352 (a : Site352 M) : Station E M := ⟨T,a.val.val,a.property,a.val.isLt⟩

def stamp352 (X u : ℝ) : Code352 M :=
  (fun a i =>
    let A := makeSite352 T a
    (decide (A.hit i g u),
      ⟨A.T.wave (A.pulse i) X g u, Nat.lt_succ_of_le (A.T.fill_binary (some (A.pulse i)) X g u)⟩),
   ⟨orderAt (1/u),by unfold orderAt;split_ifs <;> decide⟩,
   ⟨(Trace.cut 192 u).toNat,by have := Trace.cut_bounds 192 u;omega⟩)

variable (he : stamp352 T g X u = stamp352 T g X v)
include he

omit [IsGalois ℚ E] in
theorem station352 (A : Station E M) (h : A.T = T) (i : Port) :
    (A.hit i g u ↔ A.hit i g v) ∧
      A.T.wave (A.pulse i) X g u = A.T.wave (A.pulse i) X g v := by
  let a : Site352 M := ⟨⟨A.a,A.lt⟩,A.pos⟩
  have e : A = makeSite352 T a := by subst T; rfl
  have hh := congrFun (congrFun (congrArg Prod.fst he) a) i
  rw [e]
  constructor
  · have hd : decide ((makeSite352 T a).hit i g u) =
        decide ((makeSite352 T a).hit i g v) := congrArg Prod.fst hh
    exact ⟨fun h => of_decide_eq_true (hd.symm.trans (decide_eq_true h)),
      fun h => of_decide_eq_true (hd.trans (decide_eq_true h))⟩
  · exact congrArg Fin.val (congrArg Prod.snd hh)

omit [IsGalois ℚ E] in
theorem at352 (A : Station E M) (h : A.T = T)
    (q : Port → ℕ) (w : Port → Aut E → ℕ) :
    A.extn q X g u = A.extn q X g v ∧ A.core w g u = A.core w g v := by
  constructor
  · unfold Station.extn
    exact sum_congr rfl fun i _ => congrArg (q i * ·) (station352 T g he A h i).2
  · unfold Station.core
    exact sum_congr rfl fun i _ => if_congr (station352 T g he A h i).1 rfl rfl

omit [IsGalois ℚ E] [Fintype P] in
theorem sheet352 (Y : Sheet T P r) (i : P) :
    Y.sourceOrders X i g u = Y.sourceOrders X i g v := by
  unfold Sheet.sourceOrders
  simp only [Pi.add_apply]
  have h := at352 T g he _ (Y.same i) (Y.q i)
    (fun a h => if Y.mask i a h then copies r else 0)
  exact congrArg₂ Nat.add h.1 h.2

omit [IsGalois ℚ E] in
theorem rows352 (A : Station E M) (h : A.T = T) (R : Request E Z) (l : Line k) :
    A.rows R k l X g u = A.rows R k l X g v := by
  cases l with
  | none => exact (at352 T g he A h R.b R.y).1
  | some t =>
    have ha := at352 T g he A h (R.next k (t.val+1)) (R.debit k t.val)
    simp only [Station.rows,Option.elim,Station.emitted,Station.fresh,Pi.add_apply]
    exact congrArg₂ Nat.add ha.2 ha.1


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Site352
#print axioms Erdos366.Skeleton.Neutral.Code352
#print axioms Erdos366.Skeleton.Neutral.makeSite352
#print axioms Erdos366.Skeleton.Neutral.stamp352
#print axioms Erdos366.Skeleton.Neutral.station352
#print axioms Erdos366.Skeleton.Neutral.at352
#print axioms Erdos366.Skeleton.Neutral.sheet352
#print axioms Erdos366.Skeleton.Neutral.rows352
