import Height
import BO78Section

namespace Erdos366.ShadowProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
open Erdos366.RingGate Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.ShadowHeight
open Erdos366.Carry Erdos366.CarryCut Erdos366.Nested Erdos366.Splice
open Erdos366.ShadowGate Erdos366.LeafScale
open Real Polynomial
open scoped Classical

variable {O ι : Type} [CommRing O] [IsDomain O] {b : ℕ}

/-- Full coefficient table, in increasing powers of T. -/
theorem bijective (hb : 0 < b) (δ : O) : Function.Bijective (vector b δ) := by
  let q := AdjoinRoot.powerBasis' (monic_eqn hb δ)
  have aux (m : ℕ) (hm : q.dim = m) :
      Function.Bijective (fun x : Fin m → O => ∑ i, base b δ (x i) * root b δ ^ i.val) := by
    subst m
    have s : (fun x : Fin q.dim → O => ∑ i, base b δ (x i) * root b δ ^ i.val) =
        q.basis.equivFun.symm := by
      ext x
      rw [Module.Basis.equivFun_symm_apply]
      simp only [q.basis_eq_pow,Algebra.smul_def,AdjoinRoot.algebraMap_eq]
      rfl
    rw [s]
    exact q.basis.equivFun.symm.bijective
  exact aux b (by change (X ^ b - C δ).natDegree = b; exact natDegree_X_pow_sub_C)

def table (hb : 0 < b) (δ : O) (B : Vec ι ≃+ O) :
    Vec (Fin b × ι) ≃+ Extension b δ where
  toFun x := vector b δ (fun i => B (fun j => x (i,j)))
  invFun y ij := B.symm (Function.invFun (vector b δ) y ij.1) ij.2
  left_inv x := by
    funext ij
    dsimp only
    rw [Function.leftInverse_invFun (bijective hb δ).1,B.symm_apply_apply]
  right_inv y := by
    simp only [B.apply_symm_apply]
    exact Function.rightInverse_invFun (bijective hb δ).2 y
  map_add' x y := by
    simp only [Erdos366.RingGate.vector,Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change base b δ (B ((fun j => x (i,j)) + (fun j => y (i,j)))) * _ = _
    rw [map_add,map_add,add_mul]

def block (i : Fin b) (x : Vec ι) : Vec (Fin b × ι) :=
  fun k => if k.1 = i then x k.2 else 0

theorem table_block (hb : 0 < b) (δ : O) (B : Vec ι ≃+ O) (i : Fin b) (x : Vec ι) :
    table hb δ B (block i x) = base b δ (B x) * root b δ ^ i.val := by
  change (∑ k : Fin b, base b δ (B (fun j => block i x (k,j))) * root b δ ^ k.val) = _
  rw [Finset.sum_eq_single i]
  · simp [block]
  · intro k _ hk
    have hz : (fun j => block i x (k,j)) = 0 := by funext j; simp [block,hk]
    rw [hz,map_zero,map_zero,zero_mul]
  · simp

variable [DecidableEq ι]

theorem table_basis (hb : 0 < b) (δ : O) (B : Vec ι ≃+ O) (i : Fin b) (j : ι) :
    table hb δ B (basis (i,j)) = base b δ (B (basis j)) * root b δ ^ i.val := by
  have e : basis (i,j) = block i (basis j) := by
    funext ⟨k,l⟩
    by_cases hk : k = i
    · subst k; simp [basis,Pi.single_apply,block]
    · simp [basis,block,hk]
  rw [e,table_block]

/-- A product of basis elements has a single possibly nonzero block,
including at the top degree. Reduction contributes at most one δ. -/
theorem product (hb : 0 < b) (δ : O) (B : Vec ι ≃+ O)
    (i j : Fin b) (r s : ι) :
    ∃ k : Fin b, ∃ d : O, (d = 1 ∨ d = δ) ∧
      coordinates (table hb δ B) (basis (i,r)) (basis (j,s)) =
        block k (B.symm (B (basis r) * B (basis s) * d)) := by
  have reduce : ∃ k : Fin b, ∃ d : O, (d = 1 ∨ d = δ) ∧
      root b δ ^ (i.val+j.val) = base b δ d * root b δ ^ k.val := by
    by_cases h : i.val + j.val < b
    · refine ⟨⟨_,h⟩,1,Or.inl rfl,?_⟩
      rw [map_one,one_mul]
    · refine ⟨⟨i.val+j.val-b,by omega⟩,δ,Or.inr rfl,?_⟩
      rw [← root_power,← pow_add]
      exact congrArg _ (by omega : i.val+j.val = b+(i.val+j.val-b))
  obtain ⟨k,d,hd,eq⟩ := reduce
  refine ⟨k,d,hd,?_⟩
  apply (table hb δ B).injective
  change table hb δ B ((table hb δ B).symm
    (table hb δ B (basis (i,r)) * table hb δ B (basis (j,s)))) = _
  rw [AddEquiv.apply_symm_apply,table_basis,table_basis,table_block,B.apply_symm_apply,
    mul_mul_mul_comm,← pow_add,eq,map_mul,map_mul]
  ring


/-- All structure constants in the high-dimensional multiplication reduce
to two fixed-rank families in the coefficient ring. -/
theorem tensor_bound (hb : 0 < b) (δ : O) (B : Vec ι ≃+ O) {L : ℝ}
    (h : ∀ r s : ι, ∀ d : O, d = 1 ∨ d = δ →
      Bound L (B.symm (B (basis r) * B (basis s) * d))) :
    ∀ i j, Bound L (coordinates (table hb δ B) (basis i) (basis j)) := by
  rintro ⟨i,r⟩ ⟨j,s⟩
  obtain ⟨k,d,hd,e⟩ := product hb δ B i j r s
  rw [e]
  intro a
  unfold block
  split
  · exact h r s d hd a.2
  · simpa using (exp_pos L).le

variable [Fintype ι]

theorem batch_size {G : ℕ} (hb : 0 < batch G) (δ : O) (B : Vec ι ≃+ O)
    (he : 0 < Fintype.card ι) {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ r s : ι, ∀ d : O, d = 1 ∨ d = δ →
      Bound L (B.symm (B (basis r) * B (basis s) * d)))
    {β : Type} {a : β → ℝ} {t : Tree β Unit} {v : Vec (Fin (batch G) × ι)}
    (hv : Bound (sizeCost (slack G) (fun _ => coordinates (table hb δ B)) a t) v) :
    Bound (total a t + (nodes t:ℝ) *
      (log 2 + 3*((log G)^2 + 1 + log (Fintype.card ι)) + L + 2*(log G)^5)) v := by
  have hc : Fintype.card (Fin (batch G) × ι) = batch G * Fintype.card ι := by simp
  exact output_bound hl he hc (tensor_bound hb δ B h) hv

end
end Erdos366.ShadowProduct
