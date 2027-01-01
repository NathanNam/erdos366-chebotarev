import ChainEnd

/-! Assemble independent scalar schedules and keep one fixed enumeration.
The correspondence on active indices works even if whole fibers are empty. -/
namespace Global366.SlotEnergy.Component.SymBlock
open Matrix Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {I J P K : Type} [DecidableEq I] [Field K]
    (p : P ≃ J × I)

def gather (q : I → J → ℕ) (r : P) := q (p r).2 (p r).1

def pack (A : I → Matrix J J K) : Matrix P P K :=
  (blockDiagonal A).submatrix p p

theorem pack_apply (A : I → Matrix J J K) (r s : P) :
    pack p A r s = if (p r).2 = (p s).2 then A (p r).2 (p r).1 (p s).1 else 0 := rfl

theorem pack_mul [Fintype I] [Fintype J] [Fintype P] (A B : I → Matrix J J K) :
    pack p A * pack p B = pack p (fun i => A i * B i) := by
  unfold pack
  rw [submatrix_mul_equiv,blockDiagonal_mul]

def permute (e : I → Equiv.Perm J) : Equiv.Perm P where
  toFun r := p.symm (e (p r).2 (p r).1,(p r).2)
  invFun r := p.symm ((e (p r).2).symm (p r).1,(p r).2)
  left_inv r := by simp
  right_inv r := by simp

omit [DecidableEq I] in
theorem permute_apply (e : I → Equiv.Perm J) (r : P) :
    p (permute p e r) = (e (p r).2 (p r).1,(p r).2) := p.apply_symm_apply _

def unpack (o : I → J → ℕ) (k : ℕ) :
    (Σ i, Active (o i) k) ≃ Active (gather p o) k where
  toFun z := ⟨p.symm (z.2.val,z.1),by simp only [gather,Equiv.apply_symm_apply]; exact z.2.property⟩
  invFun r := ⟨(p r.val).2,(⟨(p r.val).1,r.property⟩ : Active (o (p r.val).2) k)⟩
  left_inv := by
    have hc (v w : J × I) (h : v = w)
        (hv : k ≤ o v.2 v.1) (hw : k ≤ o w.2 w.1) :
        (⟨v.2,⟨v.1,hv⟩⟩ : Σ i, Active (o i) k) = ⟨w.2,⟨w.1,hw⟩⟩ := by
      subst w
      rfl
    rintro ⟨i,⟨j,h⟩⟩
    exact hc _ (j,i) (p.apply_symm_apply _) _ h
  right_inv := by
    intro r
    apply Subtype.ext
    simp

omit [DecidableEq I] in
theorem unpack_apply (o : I → J → ℕ) (k : ℕ) (i : I) (j : Active (o i) k) :
    p (unpack p o k ⟨i,j⟩).val = (j.val,i) := p.apply_symm_apply _

theorem cut_pack (A : I → Matrix J J K) (e : I → Equiv.Perm J)
    (o : I → J → ℕ) (k : ℕ) (σ : K →+* ℂ) :
    ((cut (pack p A) (gather p o) k (permute p e)).map σ) =
      (blockDiagonal' fun i => (cut (A i) (o i) k (e i)).map σ).reindex
        (unpack p o k) (unpack p o k) := by
  ext r s
  obtain ⟨⟨i,x⟩,rfl⟩ := (unpack p o k).surjective r
  obtain ⟨⟨j,y⟩,rfl⟩ := (unpack p o k).surjective s
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,
    Matrix.map_apply,cut,pack_apply,permute_apply,unpack_apply]
  by_cases h : i = j
  · subst j
    simp
  · rw [ite_eq_right h,map_zero,blockDiagonal'_apply_ne _ _ _ h]

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms pack_mul
#print axioms cut_pack
