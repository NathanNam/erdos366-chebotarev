import IsolateSupport

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
abbrev Pair (K : Type) [Field K] [NumberField K] := (Samples K → ℕ) × (Samples K → ℕ)

def rows (A : Net.System K n) (s : A.S) : Pair K :=
  (fun z => A.src z s,fun z => A.dst z s)

def item (n : ℕ) (p : Samples K → Spec) (e : Event (Aut K)) (i : Fin (n+1)) : Pair K :=
  (fun z => e.offer p label n z i,
   fun z => if label z = e.who then e.input p n z i else e.exterior p n z)

def score (n : ℕ) (p : Samples K → Spec) (F : Pair K → ℕ) (e : Event (Aut K)) :=
  ∑ i : Fin (n+1), if e.Selected p label n i then F (item n p e i) else 0

variable {p : Samples K → Spec} {v w : State (Samples K) n} {e : Event (Aut K)}
  (F : Pair K → ℕ) (x y c d : K)

theorem supplied (A : Net.System K n) (hr : e.Ready p label v) (s : e.Aux p label n) :
    rows (A.add p label x y c d v e) (.inr s) = item n p e s.val := by
  refine Prod.ext rfl (funext (fun z => ?_))
  change e.auxOut p label v z s = if label z = e.who then e.input p n z s.val else _
  rw [Event.residual hr]
  split
  · next hz => rw [hr.own z hz]
  · rfl

theorem tally (A : Net.System K n) (hr : e.Ready p label v) :
    (∑ s, F (rows (A.add p label x y c d v e) s)) =
    (∑ s, F (rows A s)) + score n p F e := by
  change (∑ s : A.S ⊕ e.Aux p label n, F (rows (A.add p label x y c d v e) s)) = _
  rw [Fintype.sum_sum_type]
  refine congrArg₂ (·+·) rfl ?_
  simp_rw [supplied x y c d A hr]
  unfold score
  rw [← sum_filter]
  exact (Finset.sum_subtype _ (by simp) (fun i => F (item n p e i))).symm

theorem extend_sum (A : Net.System K n) (L : List (Event (Aut K))) (hr : Runs p label v L w) :
    (∑ s, F (rows (Net.extend p label x y c d A v L) s)) =
      (∑ s, F (rows A s)) + (L.map (score n p F)).sum := by
  induction L generalizing v A with
  | nil => rw [List.map_nil,List.sum_nil,add_zero]; rfl
  | cons head tail ih =>
    rw [Runs] at hr
    rw [Net.extend,ih _ hr.2,tally F x y c d A hr.1,List.map_cons,List.sum_cons,add_assoc]

theorem matrix_sum (hj : 0 < j) (he : Even n) (p : Samples K → Spec) (d₀ : Listing (Aut K)) :
    (∑ s, F (rows (Net.matrix n p label x y c d (schedule d₀ n j j)) s)) =
      ((schedule d₀ n j j).map (score n p F)).sum := by
  unfold Net.matrix
  rw [extend_sum F x y c d _ _ (complete p label d₀ hj he)]
  have h : (∑ s, F (rows (Net.beginNet K (Samples K) n) s)) = 0 :=
    show (∑ s : Empty, F (rows (Net.beginNet K (Samples K) n) s)) = 0 by simp
  rw [h,zero_add]
end Census

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.supplied
#print axioms Census.tally
#print axioms Census.extend_sum
#print axioms Census.matrix_sum
