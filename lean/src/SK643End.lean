import SK640End
import SK642End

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


open Matrix Erdos366.Change Erdos366.Hermite
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "H" => Matrix ι ι ℂ

set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

open Finset
open scoped BigOperators
variable {N : ℕ} {ω : ℂ}

variable {X C : Matrix ι ι ℂ} {r : ℝ}

theorem price643 (hw : IsPrimitiveRoot ω N) (xs : X.IsSymm) (hx : ‖X‖ < 1)
    (hc : ‖C‖ ≤ r) (hr : r < 1)
    (W h : ι → ℂ) (k : ℕ) (hk : 0 < k) (hn : 2*k+2 < N) :
    Q X W + (𝔼 t : Fin N, (increment C ((ω^t.val)^2 • X) ((ω^t.val) • W) h).re) ≤
      (1+loss642 r k)*(Q X W + (increment C 0 0 h).re) := by
  let S := Q X W + (increment C 0 0 h).re
  have hsum : -(∑ t : Fin N, tail638 X C W h k (ω^t.val)).re ≤
      (N:ℝ) * (loss642 r k * S) := by
    rw [Complex.re_sum,← Finset.sum_neg_distrib]
    have he : (∑ _t : Fin N, loss642 r k * S) = (N:ℝ) * (loss642 r k * S) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine le_trans ?_ he.le
    refine sum_le_sum fun t _ => ?_
    have hz : ‖ω^t.val‖ = 1 := by rw [norm_pow,hw.norm'_eq_one (by omega),one_pow]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
      (residualBound642 xs hx hc hr hz W h k))
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,← Complex.re_sum,
    residual640 hw hx (hc.trans_lt hr) W h k hk hn,Complex.sub_re,show (N:ℂ) = ((N:ℝ):ℂ) by simp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← le_sub_iff_add_le',div_le_iff₀ hN]
  unfold S at hsum
  linarith only [hsum]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.price643
