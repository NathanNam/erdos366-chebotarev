import SK181AuxSolo
import OAI.NumberTheory.Beal.WindowPrice.Grid

/- Signed window prices. Adapted from WindowPrice/Grid.lean, signed sheet fee.
   All calculations use the original tests and laboratories. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7600
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Filter Topology Sensor Cone OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {D : Type} {n : ℕ}

variable [DecidableEq D]
private lemma coord (i : D) (f : Fiber n i) (j : Fin (n+1)) :
    line i (j, f) i = j := by simp [line]

private lemma other (i : D) (f : Fiber n i) (j : Fin (n+1)) (k : {k : D // k ≠ i}) :
    line i (j, f) k = f k := by simp [line, k.property]

variable [Fintype D]

variable {K : Type} [Field K] {X : Type} {A : Env X}
  (P : Mux K A Unit D 1) (g : Factor)

private lemma factor_line (i : D) (f : Fiber n i) (j : Fin (n+1)) :
    (P.factor g (line i (j, f))).val =
      (P.factor g (line i (0, f))).val * ratio (P.base i) ^ j.val := by
  simp only [factor, Positive.val_mul, ratioProd]
  conv_lhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  conv_rhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [coord, other, Fin.val_zero, pow_zero, one_mul]
  ring

variable [NumberField K] [Finite X]
/-- Fee per scaled sheet for the grid with n+1 slots, after division
by that sheet's scale factor. -/
def gridFee181 (n : ℕ) : ℝ :=
  ∑ i, P.weight i * (psi (ratio (P.base i)) + (P.win i).rms181) /
    ∑ j : Fin (n+1), ratio (P.base i) ^ j.val

lemma fee_grid181 (n : ℕ) :
    (P.grid g n).fee181 =
      (∑ s : WindowProtocol D n, (P.factor g s).val) * P.gridFee181 n := by
  rw [fee181, Fintype.sum_sigma, gridFee181, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (line i).sum_comp (fun s => (P.factor g s).val), Fintype.sum_prod_type_right,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  have eq :=
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => P.factor_line g i f j
  have pos : 0 < ∑ j : Fin (n+1), ratio (P.base i) ^ j.val :=
    Finset.sum_pos (fun _ _ => pow_pos (ratio_pos _) _) Finset.univ_nonempty
  rw [eq, ← Finset.mul_sum, mul_assoc, mul_div_cancel₀ _ pos.ne']
  simp [grid, stretch, weight, div_eq_mul_inv]
  ring

omit [DecidableEq D] in
lemma Match181.limit_gridFee [Nonempty X] {t : Test K A} (hm : P.Match181 t) :
    Tendsto (P.gridFee181) atTop (𝓝 t.fee181) := by
  rw [← hm.fee]
  refine tendsto_finsetSum _ fun i _ => ?_
  let q := ratio (P.base i)
  have lim : Tendsto (fun n : ℕ => ∑ j : Fin (n+1), q ^ j.val) atTop
      (𝓝 (1-q)⁻¹) := by
    simp only [Fin.sum_univ_eq_sum_range (fun j => q^j)]
    exact (hasSum_geometric_of_lt_one (ratio_pos _).le
      (ratio_lt _)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have width : (P.base i).width = (1-q) / (P.base i).lo := by
    rw [Band.width, sub_div, show q = _ / _ from rfl,
      div_right_comm (P.base i).lo, div_self (P.base i).pos.ne']
  rw [show (Cmd.win (P.win i) (P.base i)).fee181 =
      P.weight i * (psi q + (P.win i).rms181) / (1-q)⁻¹ by
        simp only [Cmd.fee181, width, weight, div_inv_eq_mul, q, ratio]; ring]
  exact tendsto_const_nhds.div lim
    (inv_ne_zero (sub_pos.mpr (ratio_lt _)).ne')

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

#print axioms OAI.NumberTheory.Beal.WindowPrice.Mux.gridFee181
#print axioms OAI.NumberTheory.Beal.WindowPrice.Mux.fee_grid181
#print axioms OAI.NumberTheory.Beal.WindowPrice.Mux.Match181.limit_gridFee
