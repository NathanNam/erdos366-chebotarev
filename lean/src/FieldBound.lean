import Product
import LetterBounds
import Mathlib.NumberTheory.NumberField.House

namespace Erdos366.ShadowField
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open Erdos366.RingGate Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.ShadowHeight
open Erdos366.Carry Erdos366.CarryCut Erdos366.Nested Erdos366.Splice
open Erdos366.ShadowGate Erdos366.LeafScale Erdos366.ShadowProduct
open Real NumberField NumberField.canonicalEmbedding Module
open scoped Classical

variable (E : Type) [Field E] [NumberField E]

abbrev Index := Free.ChooseBasisIndex ℤ (𝓞 E)

def frame : Vec (Index E) ≃+ 𝓞 E := (RingOfIntegers.basis E).equivFun.symm.toAddEquiv

/-- The field loss is independent of the batch dimension. -/
structure Control (K : ℝ) : Prop where
  pos : 1 < K
  rows : ∀ σ : E →+* ℂ, mass σ ≤ K
  inv : ∀ x : 𝓞 E, ∀ i, (((frame E).symm x i).natAbs : ℝ) ≤ K * house (x:E)

theorem control : ∃ K, Control E K := by
  obtain ⟨M,hM,hm,_⟩ := Erdos366.LetterPrice.field_constant E
  have upper : ∃ C : ℝ, ∀ (x : 𝓞 E) (i : Index E),
      (((frame E).symm x i).natAbs : ℝ) ≤ C * house (x:E) := by
    have aux := NumberField.house.basis_repr_norm_le_const_mul_house E
    simp only [Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
      NumberField.integralBasis_repr_apply, algebraMap_int_eq, eq_intCast, Rat.cast_intCast,
      Complex.norm_intCast] at aux
    have wrap (C : ℝ) (a : ∀ (x : 𝓞 E) (j : E →+* ℂ),
        |((RingOfIntegers.basis E).repr x (equivReindex E j) : ℝ)| ≤ C * house (x:E)) :
        ∃ D : ℝ, ∀ (x : 𝓞 E) (i : Index E),
          (((frame E).symm x i).natAbs : ℝ) ≤ D * house (x:E) := by
      refine ⟨C,fun x i => ?_⟩
      have h := a x ((equivReindex E).symm i)
      rw [Equiv.apply_symm_apply] at h
      change (((RingOfIntegers.basis E).repr x i).natAbs : ℝ) ≤ _
      simpa only [Nat.cast_natAbs,Int.cast_abs] using h
    exact wrap _ aux
  obtain ⟨C,hC⟩ := upper
  refine ⟨max M C,⟨lt_of_lt_of_le hM (le_max_left _ _),fun σ => (hm σ).trans (le_max_left _ _),?_⟩⟩
  exact fun x i => (hC x i).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (house_nonneg _))

variable {E} {K Y : ℝ}

theorem inwards (c : Control E K) {x : 𝓞 E}
    (hx : ∀ σ : E →+* ℂ, ‖σ x‖ ≤ exp Y) :
    Bound (Y + log K) ((frame E).symm x) := by
  have h : house (x:E) ≤ exp Y := (pi_norm_le_iff_of_nonneg (exp_pos Y).le).mpr hx
  have k : 0 < K := zero_lt_one.trans c.pos
  intro i
  rw [exp_add,exp_log k,mul_comm]
  exact (c.inv x i).trans (mul_le_mul_of_nonneg_left h k.le)

theorem outwards (c : Control E K) {x : 𝓞 E} (hx : Bound Y ((frame E).symm x))
    (σ : E →+* ℂ) : ‖σ x‖ ≤ exp (Y + log K) := by
  let B := RingOfIntegers.basis E
  let f := σ.comp (algebraMap (𝓞 E) E)
  change ‖f x‖ ≤ _
  have hg : 0 < K := zero_lt_one.trans c.pos
  rw [exp_add,exp_log hg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (c.rows σ) (exp_pos _).le)
  conv_lhs => rw [← B.sum_repr x]
  rw [map_sum,Erdos366.RingGate.mass,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_zsmul,zsmul_eq_mul,norm_mul,Complex.norm_intCast]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hi : ((B.repr x i).natAbs : ℝ) ≤ exp Y := hx i
  rwa [Nat.cast_natAbs,Int.cast_abs] at hi


theorem on_basis (c : Control E K) (i : Index E) (σ : E →+* ℂ) :
    ‖σ (frame E (basis i))‖ ≤ K := by
  have h : Bound 0 ((frame E).symm (frame E (basis i))) := by
    rw [AddEquiv.symm_apply_apply]
    intro j
    by_cases hj : j = i <;> simp [basis,hj]
  simpa only [zero_add,exp_log (zero_lt_one.trans c.pos)] using outwards c h σ

/-- The two classes of products in the coefficient ring need only one
fixed field constant and the log height of δ. -/
theorem coefficients (c : Control E K) {δ : 𝓞 E} {J : ℝ} (hj : 0 ≤ J)
    (hδ : ∀ σ : E →+* ℂ, ‖σ δ‖ ≤ exp J) (r s : Index E) (d : 𝓞 E)
    (hd : d = 1 ∨ d = δ) :
    Bound (log K + log K + J + log K)
      ((frame E).symm (frame E (basis r) * frame E (basis s) * d)) := by
  refine inwards c (fun σ => ?_)
  have k := zero_lt_one.trans c.pos
  have e : ‖σ d‖ ≤ exp J := by
    rcases hd with rfl|rfl
    · simpa using one_le_exp hj
    exact hδ σ
  rw [exp_add,exp_add,exp_log k]
  let f := σ.comp (algebraMap (𝓞 E) E)
  change ‖f (frame E (basis r) * frame E (basis s) * d)‖ ≤ _
  simp only [map_mul,norm_mul]
  exact mul_le_mul (mul_le_mul (on_basis c r σ) (on_basis c s σ) (norm_nonneg _) k.le)
    e (norm_nonneg _) (by positivity)

/-- Logarithmic δ estimate with the same representative as in AlphabetAt. -/
def primesCost (S : Finset ℕ) (K : ℝ) := log ((1 + ((∏ q ∈ S, q^2 : ℕ) : ℝ))*K)

theorem delta (c : Control E K) (S : Finset ℕ) {p : ℕ} (hp : 0 < p) (ho : p ∉ S)
    {δ : 𝓞 E} (bd : ∀ σ : E →+* ℂ,
      ‖σ δ‖ ≤ (((∏ q ∈ insert p S, q^2) / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ)
    (σ : E →+* ℂ) : ‖σ δ‖ ≤ exp (2 * log p + primesCost S K) := by
  have k := zero_lt_one.trans c.pos
  have h : ((((∏ q ∈ insert p S, q^2) / 2 : ℕ) : ℝ)) ≤
      (p:ℝ)^2 * (1 + ((∏ q ∈ S, q^2 : ℕ) : ℝ)) := by
    refine (Erdos366.LetterPrice.half _).trans ?_
    rw [Finset.prod_insert ho,Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [exp_add, show 2 * log p = log ((p:ℝ)^2) by rw [log_pow];norm_num,
    exp_log (by positivity),primesCost,exp_log (by positivity),← mul_assoc]
  exact (bd σ).trans ((mul_le_mul_of_nonneg_left (c.rows σ) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right h k.le))

/-- An output bound in the original embeddings, using exactly the
integer coordinate layout of the power basis and the centered δ bound. -/
theorem output (c : Control E K) {G : ℕ} (hb : 0 < batch G)
    (S : Finset ℕ) {p : ℕ} (hp : 0 < p) (ho : p ∉ S)
    {δ : 𝓞 E} (bd : ∀ σ : E →+* ℂ,
      ‖σ δ‖ ≤ (((∏ q ∈ insert p S, q^2) / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ)
    {β : Type} {a : β → ℝ} {t : Tree β Unit}
    {v : Vec (Fin (batch G) × Index E)}
    (hv : Bound (sizeCost (slack G) (fun _ => coordinates (table hb δ (frame E))) a t) v)
    (i : Fin (batch G)) (σ : E →+* ℂ) :
    ‖σ (frame E (fun j => v (i,j)))‖ ≤
      exp (total a t + (nodes t:ℝ) *
        (log 2 + 3*((log G)^2 + 1 + log (finrank ℚ E)) +
          (log K + log K + (2 * log p + primesCost S K) + log K) + 2*(log G)^5) + log K) := by
  have hk : 0 ≤ log K := log_nonneg c.pos.le
  have hj : 0 ≤ 2 * log p + primesCost S K := by
    unfold primesCost
    exact add_nonneg (mul_nonneg (by norm_num) (log_natCast_nonneg p))
      (log_nonneg (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_right (by positivity)) c.pos.le))
  have ec : Fintype.card (Index E) = finrank ℚ E :=
    (finrank_eq_card_chooseBasisIndex ℤ (𝓞 E)).symm.trans (RingOfIntegers.rank E)
  have he : 0 < Fintype.card (Index E) := ec.symm ▸ finrank_pos
  have h := batch_size hb δ (frame E) he (by positivity) (coefficients c hj (delta c S hp ho bd)) hv
  rw [ec] at h
  refine outwards c ?_ σ
  rw [AddEquiv.symm_apply_apply]
  exact fun j => h (i,j)

/-- Matrix multiplication on a letter before applying the shadow. -/
theorem input (c : Control E K) {G : ℕ}
    (M : Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (hm : ∀ i j (σ : E →+* ℂ), ‖σ (M i j)‖ ≤ exp (3 * (log G)^3))
    (x : Fin (batch G) → 𝓞 E) (hx : ∀ i (σ : E →+* ℂ), ‖σ (x i)‖ ≤ exp Y) :
    Bound ((log G)^2 + 1 + (3*(log G)^3 + Y) + log K)
      (fun ij : Fin (batch G) × Index E => (frame E).symm (M.mulVec x ij.1) ij.2) := by
  rintro ⟨i,j⟩
  refine inwards c (x := M.mulVec x i) ?_ j
  intro σ
  let f := σ.comp (algebraMap (𝓞 E) E)
  change ‖f (∑ k, M i k * x k)‖ ≤ _
  rw [map_sum, exp_add]
  calc
    _ ≤ ∑ _ : Fin (batch G), exp (3 * (log G)^3 + Y) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [map_mul,norm_mul,exp_add]
      exact mul_le_mul (hm i k σ) (hx k σ) (norm_nonneg _) (exp_pos _).le
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((log_le_iff_le_exp (batch_pos G)).mp (log_batch G).2) (exp_pos _).le

end
end Erdos366.ShadowField
