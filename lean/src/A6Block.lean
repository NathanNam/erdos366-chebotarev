import A6Data
import A6Inv
import Mathlib.Algebra.Order.Star.Real

/-!
Sign blocks in Lemma A6. For each column we take the order in which
its sign is processed first. The other order supplies its residual
after projection off the opposite sign.
-/
noncomputable section
open Finset Matrix
namespace Erdos366.A6.Bands
variable {ι : Type} [LinearOrder ι] (s : Bands ι)

def Gsplit (P : Matrix ι ι ℝ) : Matrix ι ι ℝ := Matrix.of fun i j =>
  if s.b i < 0 ↔ s.b j < 0 then P i j else 0

def Ksplit (P : Matrix ι ι ℝ) : Matrix ι ι ℝ := Matrix.of fun i j =>
  if s.b i < 0 ↔ s.b j < 0 then 0 else -P i j

private def firstBlock (R S : Matrix ι ι ℝ) : Matrix ι ι ℝ := Matrix.of fun i j =>
  if s.b j < 0 then R i j else S i j

private def lastBlock (R S : Matrix ι ι ℝ) : Matrix ι ι ℝ := Matrix.of fun i j =>
  if s.b i < 0 ↔ s.b j < 0 then (if s.b j < 0 then S i j else R i j) else 0

private def across (R S : Matrix ι ι ℝ) : Matrix ι ι ℝ := Matrix.of fun i j =>
  if s.b i < 0 ↔ s.b j < 0 then 0 else (if s.b j < 0 then S i j else R i j)

private theorem block_lt {i j : ι} (hi : s.b i < 0) (hj : ¬s.b j < 0) : i < j := by
  by_contra! h
  rcases h.eq_or_lt with he | hl
  · exact hj (he.symm ▸ hi)
  · exact hj ((s.sep hl).trans ((s.width i).trans hi))

variable [Fintype ι]
variable (R S : Matrix ι ι ℝ)
  (hu : ∀ i j, j < i → R i j = 0) (hl : ∀ i j, i < j → S i j = 0)
  (hr : ∀ i, 0 < R i i) (hs : ∀ i, 0 < S i i)
  (he : Rᵀ * R = Sᵀ * S)

include hu hl he in
private theorem gram_first :
    s.Gsplit (Rᵀ * R) = (s.firstBlock R S)ᵀ * s.firstBlock R S := by
  ext i j
  by_cases hi : s.b i < 0 <;> by_cases hj : s.b j < 0
  · simp [Gsplit, firstBlock, hi, hj, Matrix.mul_apply]
  · simp only [Gsplit, Matrix.of_apply, hi, hj, iff_false, not_true_eq_false,
      ite_false, Matrix.mul_apply, transpose_apply]
    symm
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : s.b k < 0
    · simp [firstBlock, hi, hj, hl k j (s.block_lt hk hj)]
    · simp [firstBlock, hi, hj, hu k i (s.block_lt hi hk)]
  · simp only [Gsplit, Matrix.of_apply, hi, hj, iff_true, ite_false, Matrix.mul_apply,
      transpose_apply]
    symm
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : s.b k < 0
    · simp [firstBlock, hi, hj, hl k i (s.block_lt hk hi)]
    · simp [firstBlock, hi, hj, hu k j (s.block_lt hj hk)]
  · rw [he]
    simp [Gsplit, firstBlock, hi, hj, Matrix.mul_apply]

include he in
private theorem gram_last :
    s.Gsplit (Rᵀ * R) =
      (s.lastBlock R S)ᵀ * s.lastBlock R S + (s.across R S)ᵀ * s.across R S := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← sum_add_distrib]
  by_cases hi : s.b i < 0 <;> by_cases hj : s.b j < 0
  · rw [he]
    simp only [Gsplit, Matrix.of_apply, hi, hj, ite_true, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : s.b k < 0 <;> simp [lastBlock, across, hi, hj, hk]
  · simp only [Gsplit, Matrix.of_apply, hi, hj, iff_false, not_true_eq_false, ite_false]
    symm
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : s.b k < 0 <;> simp [lastBlock, across, hi, hj, hk]
  · simp only [Gsplit, Matrix.of_apply, hi, hj, iff_true, ite_false]
    symm
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : s.b k < 0 <;> simp [lastBlock, across, hi, hj, hk]
  · simp only [Gsplit, Matrix.of_apply, hi, hj, iff_self, ite_true, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : s.b k < 0 <;> simp [lastBlock, across, hi, hj, hk]


include hu hl he in
private theorem gram_across :
    -(s.Ksplit (Rᵀ * R)) = (s.firstBlock R S)ᵀ * s.across R S := by
  ext i j
  rw [Matrix.neg_apply, Matrix.mul_apply]
  by_cases hi : s.b i < 0 <;> by_cases hj : s.b j < 0
  · simp only [Ksplit, Matrix.of_apply, hi, hj, ite_true, neg_zero]
    symm
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : s.b k < 0
    · simp [firstBlock, across, hi, hj, hk]
    · simp [firstBlock, across, hi, hj, hk, hu k i (s.block_lt hi hk)]
  · simp only [Ksplit, Matrix.of_apply, hi, hj, iff_false, not_true_eq_false, ite_false,
      neg_neg, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : s.b k < 0
    · simp [firstBlock, across, hi, hj, hk]
    · simp [firstBlock, across, hi, hj, hk, hu k i (s.block_lt hi hk)]
  · rw [he]
    simp only [Ksplit, Matrix.of_apply, hi, hj, iff_true, ite_false, neg_neg, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : s.b k < 0
    · simp [firstBlock, across, hi, hj, hk, hl k i (s.block_lt hk hi)]
    · simp [firstBlock, across, hi, hj, hk]
  · simp only [Ksplit, Matrix.of_apply, hi, hj, iff_self, ite_true, neg_zero]
    symm
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : s.b k < 0
    · simp [firstBlock, across, hi, hj, hk, hl k i (s.block_lt hk hi)]
    · simp [firstBlock, across, hi, hj, hk]

private theorem gram_pos (M : Matrix ι ι ℝ) (hm : IsUnit M) :
    (Mᵀ * M).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.conjTranspose_mul_self M (Matrix.mulVec_injective_iff_isUnit.mpr hm)

private theorem schur_blocks (G K D C L : Matrix ι ι ℝ)
    (hd : IsUnit D) (hk : K.IsSymm) (hg : G = Dᵀ * D)
    (hc : -K = Dᵀ * C) (hlast : G = Lᵀ * L + Cᵀ * C) :
    G - K * G⁻¹ * K = Lᵀ * L := by
  have hd' := (Matrix.isUnit_iff_isUnit_det D).mp hd
  have ht : -K = Cᵀ * D := by
    simpa only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
      show Kᵀ = K from hk] using congrArg Matrix.transpose hc
  have hx : K * G⁻¹ * K = Cᵀ * C := by
    calc
      K * G⁻¹ * K = (-K) * G⁻¹ * (-K) := by rw [Matrix.neg_mul, neg_mul_neg]
      _ = (Cᵀ * D) * G⁻¹ * (Dᵀ * C) :=
        congrArg₂ (· * ·) (congrArg (· * G⁻¹) ht) hc
      _ = Cᵀ * C := by
        rw [hg, Matrix.mul_inv_rev, Matrix.mul_assoc Cᵀ, ← Matrix.mul_assoc D,
          Matrix.mul_nonsing_inv _ hd', Matrix.one_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc Dᵀ⁻¹, Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]),
          Matrix.one_mul]
  rw [hx, sub_eq_iff_eq_add]
  exact hlast


omit [Fintype ι] in
include hu hl in
private theorem first_order (i j : ι)
    (h : s.q i < s.q j ∨ (s.q i = s.q j ∧ j < i)) : s.firstBlock R S i j = 0 := by
  have ha : StrictMono s.a := fun k l hkl => (s.width k).trans (s.sep hkl)
  have hb : StrictMono s.b := fun _ l hkl => (s.sep hkl).trans (s.width l)
  by_cases hi : s.b i < 0 <;> by_cases hj : s.b j < 0
  · simp only [q, hi, hj, ite_true, neg_lt_neg_iff, hb.lt_iff_lt] at h
    simp [firstBlock, hj, hu i j (h.elim id And.right)]
  · simp [firstBlock, hj, hl i j (s.block_lt hi hj)]
  · simp [firstBlock, hj, hu i j (s.block_lt hj hi)]
  · simp only [q, hi, hj, ite_false, ha.lt_iff_lt, ha.injective.eq_iff] at h
    have hij : i < j := h.resolve_right (fun hc => hc.2.ne hc.1.symm)
    simp [firstBlock, hj, hl i j hij]

omit [Fintype ι] in
include hu hl in
private theorem last_order (i j : ι)
    (h : s.p j < s.p i ∨ (s.p j = s.p i ∧ i < j)) : s.lastBlock R S i j = 0 := by
  have ha : StrictMono s.a := fun k _ hkl => (s.width k).trans (s.sep hkl)
  have hb : StrictMono s.b := fun _ l hkl => (s.sep hkl).trans (s.width l)
  by_cases hi : s.b i < 0 <;> by_cases hj : s.b j < 0
  · simp only [p, hi, hj, ite_true, neg_lt_neg_iff, ha.lt_iff_lt] at h
    simp [lastBlock, hi, hj, hl i j (h.elim id And.right)]
  · simp [lastBlock, hi, hj]
  · simp [lastBlock, hi, hj]
  · simp only [p, hi, hj, ite_false, hb.lt_iff_lt, hb.injective.eq_iff] at h
    have hji : j < i := h.resolve_right (fun hc => hc.2.ne hc.1.symm)
    simp [lastBlock, hi, hj, hu i j hji]

include hu hl hr hs he in
theorem blocks : ∃ L U, s.admissible (s.Gsplit (Rᵀ * R)) (s.Ksplit (Rᵀ * R)) L U ∧
    (∀ i, L i i = if s.b i < 0 then S i i else R i i) ∧
    (∀ i, U i i = (if s.b i < 0 then R i i else S i i)⁻¹) := by
  let D := s.firstBlock R S
  let L := s.lastBlock R S
  let G := s.Gsplit (Rᵀ * R)
  let K := s.Ksplit (Rᵀ * R)
  have hd : ∀ i, 0 < D i i := by
    intro i
    change 0 < if s.b i < 0 then R i i else S i i
    split
    · exact hr i
    · exact hs i
  have hdL : ∀ i, L i i = if s.b i < 0 then S i i else R i i := by
    intro i
    simp [L, lastBlock]
  have hL : ∀ i, 0 < L i i := by
    intro i
    rw [hdL]
    split
    · exact hs i
    · exact hr i
  have htL := s.last_order R S hu hl
  have hunitL := unit_lower L s.p hL htL
  obtain ⟨hunit, hdiag, htri⟩ := inv_upper D s.q hd (s.first_order R S hu hl)
  have hG : G = Dᵀ * D := s.gram_first R S hu hl he
  have hK : K.IsSymm := by
    have hsym : (Rᵀ * R)ᵀ = Rᵀ * R := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    ext i j
    have hji : (Rᵀ * R) j i = (Rᵀ * R) i j :=
      congrArg (fun M : Matrix ι ι ℝ => M i j) hsym
    simp only [K, Ksplit, Matrix.transpose_apply, Matrix.of_apply, hji]
    simp only [iff_comm]
  have hschur : G - K * G⁻¹ * K = Lᵀ * L := schur_blocks G K D (s.across R S) L
    hunit hK hG (s.gram_across R S hu hl he) (s.gram_last R S he)
  refine ⟨L, D⁻¹, ?_, hdL, hdiag⟩
  change s.admissible G K L D⁻¹
  refine ⟨?_, hK, ?_, ?_, ?_, hschur, ?_, hL, htri, htL⟩
  · rw [hG, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [hG]
    exact gram_pos D hunit
  · rw [hschur]
    exact gram_pos L hunitL
  · rw [Matrix.nonsing_inv_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hunit)]
    exact hG
  · intro i
    rw [hdiag]
    exact inv_pos.mpr (hd i)

#print axioms block_lt
#print axioms gram_first
#print axioms gram_last
#print axioms gram_across
#print axioms gram_pos
#print axioms schur_blocks
#print axioms first_order
#print axioms last_order
#print axioms blocks

end Erdos366.A6.Bands
