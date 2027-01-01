import IsolateHSRows

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
open GainLink.Packet NumberField Finset Station
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I J R K : Type} {k n : ℕ} [Field K] [NumberField K]

variable [Fintype I] [Fintype J] (k : ℕ) (B : I → Coord n J → ℂ)

def symEnergy := ∑ i, sym (B i)
def scalarEnergy := ∑ i, ∑ j, ‖B i (.inr j)‖^2

theorem row_source (i : I) :
    (∑ a : Issued k, row (expand k B (.inl (i,a)))) =
      sym (B i) + (2*(k:ℝ)+1)*(∑ j, ‖B i (.inr j)‖^2) + 4*(2*k+1)+4*k := by
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Fintype.sum_option,expand,row_seed,row_feed,row_fresh,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem row_sink (j : J) :
    (∑ t : Fin (2*k), row (expand k B (.inr (j,t)))) = 2*(k:ℝ) := by
  simp [expand,row_fresh]

variable (X : (K →ₐ[ℚ] ℂ) → I → Coord n J → ℂ) (τ : K →ₐ[ℚ] ℂ)
theorem compact :
    Inputs.idealHS2 X τ = symEnergy (X τ) + scalarEnergy (X τ) := by
  change (∑ i, row (X τ i)) = _
  simp only [row_eq,sum_add_distrib,symEnergy,scalarEnergy]

theorem exact_cost :
    Inputs.idealHS2 (fun ρ => expand k (X ρ)) τ =
      symEnergy (X τ) + (2*(k:ℝ)+1)*scalarEnergy (X τ) +
      4*(2*k+1)*Fintype.card I + 2*k*(2*(Fintype.card I:ℝ) + Fintype.card J) := by
  change (∑ i, row (expand k (X τ) i)) = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [row_source,row_sink,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ←mul_sum,symEnergy,scalarEnergy]
  ring

omit [Fintype J] in
theorem sym_nonneg : 0 ≤ symEnergy B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (coordWeight_pos _).le

theorem upper :
    Inputs.idealHS2 (fun ρ => expand k (X ρ)) τ ≤
      (2*(k:ℝ)+1)*Inputs.idealHS2 X τ +
        (12*k+4)*(Fintype.card I + (Fintype.card J:ℝ)) := by
  rw [exact_cost k X τ,compact X τ]
  have h1 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sym_nonneg (X τ))
  have h2 : 0 ≤ (10*(k:ℝ)+4)*Fintype.card J := by positivity
  linarith only [h1,h2]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
#print axioms row_source
#print axioms row_sink
#print axioms compact
#print axioms exact_cost
#print axioms sym_nonneg
#print axioms upper
