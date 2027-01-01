import SplitFactor

namespace Split366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1300

open scoped Classical

def orient (u : ℕ) (A t : Qbar) : Qbar := if face u A t = 0 then t else t⁻¹

theorem same (σ : Qbar →+* Qbar) (u : ℕ) (A t : Qbar) (hs : σ A=A) :
    σ (orient u A t) = orient u A (σ t) := by
  have he : face u A (σ t)=0 ↔ face u A t=0 := by
    have h : σ (face u A t) = face u A (σ t) := by rw [face_map,hs]
    rw [← h]
    exact map_eq_zero_iff σ σ.injective
  by_cases h : face u A t = 0
  · rw [orient,ite_eq_left h,orient,ite_eq_left (he.mpr h)]
  rw [orient,ite_eq_right h,map_inv₀,orient,ite_eq_right (mt he.mp h)]

theorem changed (σ : Qbar →+* Qbar) (u : ℕ) (A t : Qbar)
    (hu : (u:Qbar) ≠ 0) (ha : A ≠ 0) (ht : t ≠ 0)
    (hs : σ A= -A) (hz : face u A t * face u (-A) t = 0) :
    (σ (orient u A t))⁻¹ = orient u A (σ t) := by
  have he : face u A (σ t)=0 ↔ face u (-A) t=0 := by
    have h : σ (face u (-A) t) = face u A (σ t) := by
      rw [face_map,map_neg,hs,neg_neg]
    rw [← h]
    exact map_eq_zero_iff σ σ.injective
  by_cases h : face u A t = 0
  · rw [orient,ite_eq_left h,orient,ite_eq_right (mt he.mp (separate hu ha ht h))]
  rw [orient,ite_eq_right h,map_inv₀,inv_inv,orient,ite_eq_left (he.mpr ((mul_eq_zero.mp hz).resolve_left h))]

theorem frame {Y : Qbar} {w v : Fin 4 → Qbar} {B : ℤ}
    (h : Factored Y w) (h' : Factored (-Y) v) (hy : Y^2=(B:Qbar))
    (h1 : B ≠ 1) (u l : ℕ) (hu : 1 < u) (hl : u = 1+3*l^2)
    (hb : (B:Qbar)=1-(u:Qbar)^3)
    (ω : Qbar) (hω : hex.Root ω) :
    ∃ R : Finset Qbar, R.card ≤ 8 ∧ inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧
      (∀ i, pair w v i ∈ R ∨ (pair w v i)⁻¹ ∈ R) := by
  let A : Qbar := (l:Qbar)*(2*ω+1)
  have ha : A^2 = 1 - (u:Qbar) := by
    have hw : ω^2+ω+1=0 := by simpa [Root,Shape.e] using hω
    unfold A
    rw [hl]
    push_cast
    linear_combination 4*(l:Qbar)^2*hw
  have hn : A ≠ 0 := by
    intro bad
    rw [bad,zero_pow (by decide : 2≠0)] at ha
    have he : (1:Qbar) = u := sub_eq_zero.mp ha.symm
    exact hu.ne (by exact_mod_cast he)
  have un : (u:Qbar) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  let t := pair w v
  have perm (σ : Qbar →+* Qbar) (i) : ∃ j, σ (t i)=t j := by
    obtain ⟨Z,sz,rz⟩ := pair_root h h' hy σ i
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sz.trans hy.symm) with eq|eq
    · rw [eq] at rz
      obtain ⟨j,_,a⟩ := Finset.prod_eq_zero_iff.mp ((h _).trans rz)
      exact ⟨(true,j),sub_eq_zero.mp a⟩
    · rw [eq] at rz
      obtain ⟨j,_,a⟩ := Finset.prod_eq_zero_iff.mp ((h' _).trans rz)
      exact ⟨(false,j),sub_eq_zero.mp a⟩
  have roots (i) : face u A (t i) * face u (-A) (t i) = 0 := by
    rw [← both (hy.trans hb) ha]
    rcases i with ⟨_ | _,j⟩
    · exact mul_eq_zero_of_right _ (h'.root j)
    · exact mul_eq_zero_of_left (h.root j) _
  let R := Finset.univ.image fun i => orient u A (t i)
  have mem (i) : orient u A (t i) ∈ R := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  refine ⟨R,Finset.card_image_le.trans (by simp),?_,?_,?_⟩
  · intro x hx σ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,eq⟩ := perm σ i
    constructor
    · intro he
      have hs : σ A=A := by simp [A,map_ofNat,he]
      rw [same σ _ _ _ hs,eq]
      exact mem j
    · intro he
      have hs : σ A= -A := by
        unfold A
        rw [map_mul,map_natCast,root_action ω hω σ he,mul_neg]
      rw [changed σ _ _ _ un hn (pair_nz h h' i) hs (roots i),eq]
      exact mem j
  · obtain ⟨_,_,_,avoid,present⟩ := OcticGlobal.envelope h h' hy h1 ω
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨nz,n1,n2⟩ := avoid _ (present i)
    unfold orient
    split
    · exact ⟨nz,n1,n2⟩
    · exact ⟨inv_ne_zero nz,fun e => n1 (by simpa using congrArg Inv.inv e),
        fun e => n2 (by simpa using congrArg Inv.inv e)⟩
  · intro i
    have e := mem i
    unfold orient at e
    split at e
    · exact .inl e
    · exact .inr e

end
end Split366
#print axioms Split366.same
#print axioms Split366.changed
#print axioms Split366.frame
