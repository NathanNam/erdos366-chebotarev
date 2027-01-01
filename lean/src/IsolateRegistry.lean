import IsolateItems
import IsolateFiber

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
variable (T : Slots K M) (C : Axis T) (n j : ℕ)
  (x y c d : K) (d₀ : Listing (Aut K))

def network : Net.System K n :=
  Net.matrix n (ownerProfile T C) label x y c d (schedule d₀ n j j)

abbrev Chosen (T : Slots K M) (C : Axis T) (n j : ℕ) :=
  {v : Move K n j // used T C v}

theorem total (hj : 0 < j) (he : Even n) (F : Pair K → ℕ) :
    (∑ s, F (rows (network T C n j x y c d d₀) s)) =
    ∑ v : Chosen T C n j, F (pair T v.val) := by
  unfold network
  rw [matrix_sum F x y c d hj he,by_actor]
  rw [← Finset.sum_subtype (univ.filter (fun v : Move K n j => used T C v))
    (by simp) (fun v => F (pair T v)),sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  simp only [score]
  rw [by_indices j n,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => sum_congr rfl fun b _ => ?_
  let v : Move K n j := (h,i,t,b)
  change (if used T C v then F (item n (ownerProfile T C) (action n t h b) i) else 0) =
    (if used T C v then F (pair T v) else 0)
  by_cases hv : used T C v
  · rw [ite_eq_left hv,ite_eq_left hv]
    exact congrArg F (item_eq T C n j hj v hv)
  · rw [ite_eq_right hv,ite_eq_right hv]

theorem registration (hj : 0 < j) (he : Even n) :
    let A := network T C n j x y c d d₀
    ∃ f : A.S ≃ Chosen T C n j, ∀ s, pair T (f s).val = rows A s :=
  match_fibers (rows (network T C n j x y c d d₀)) (fun v : Chosen T C n j => pair T v.val)
    (total T C n j x y c d d₀ hj he)

end Census

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.total
#print axioms Census.registration
