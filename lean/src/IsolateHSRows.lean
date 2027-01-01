import IsolateHS

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
open GainLink.Packet NumberField Finset Station
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I J R K : Type} {k n : ℕ} [Field K] [NumberField K]

variable {S : Type}

def sym (x : Coord n S → ℂ) :=
  ∑ v : Fin (n+1), ‖Inputs.idealRow x (.inl v)‖^2 / coordWeight (S:=S) (.inl v)

def row [Fintype S] (x : Coord n S → ℂ) :=
  ∑ v, ‖Inputs.idealRow x v‖^2 / coordWeight v

theorem row_eq [Fintype S] (x : Coord n S → ℂ) :
    row x = sym x + ∑ s, ‖x (.inr s)‖^2 := by
  rw [row,Fintype.sum_sum_type]
  simp only [sym,Inputs.idealRow,coordWeight,Sum.elim_inr,div_one]

theorem sym_zero (x : Coord n S → ℂ) (hx : ∀ i, x (.inl i) = 0) :
    sym x = 0 := by
  simp [sym,Inputs.idealRow,hx]

variable [Fintype I] [Fintype J]
theorem row_fresh (j : Lowering I J) (t : Fin (2*k)) :
    row (fresh (n:=n) j t) = 1 := by
  rw [row_eq, sym_zero _ (fun i => by simp [fresh]),zero_add]
  rw [sum_eq_single (j,some t)]
  · simp [fresh]
  · intro a _ h
    simp [fresh,h]
  · simp

theorem row_feed (i : I) (b : Bool) :
    row (feed (J:=J) (n:=n) k i b) = 2*(k:ℝ)+1 := by
  rw [row_eq,sym_zero _ (fun _ => rfl),zero_add,Fintype.sum_prod_type,
    sum_eq_single (Sum.inl (i,b))]
  · simp [feed,chain_norm,Line]
  · intro a _ h
    simp [feed,chain_norm,h]
  · simp

theorem row_seed (B : I → Coord n J → ℂ) (i : I) :
    row (seed k B i) =
    sym (B i) + (2*(k:ℝ)+1)*(2 + ∑ j, ‖B i (.inr j)‖^2) := by
  have h : sym (seed k B i) = sym (B i) := rfl
  rw [row_eq,h,Fintype.sum_prod_type,Fintype.sum_sum_type]
  rw [Fintype.sum_prod_type,sum_eq_single i]
  · simp [seed,chain_norm,Line,sum_const,←mul_sum]
    ring
  · intro d _ hd
    simp [seed,chain_norm,hd]
  · simp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
#print axioms row_eq
#print axioms sym_zero
#print axioms row_fresh
#print axioms row_feed
#print axioms row_seed
