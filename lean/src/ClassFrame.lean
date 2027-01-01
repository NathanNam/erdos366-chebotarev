import SplitFrame

namespace Class366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal
variable {Y : Qbar} {w v : Fin 4 → Qbar} {B : ℤ}

theorem face_map (σ : Qbar →+* Qbar) (A t : Qbar) : σ (F A t) = F (σ A) (σ t) := by
  simp [F,map_ofNat]

theorem separate {A t : Qbar} (ha : A ≠ 0) (ht : t ≠ 0) (hp : F A t = 0) (hm : F (-A) t = 0) : False := by
  unfold F at hp hm
  have e : 16*A*t^3=0 := by linear_combination hm-hp
  exact mul_ne_zero (mul_ne_zero (by norm_num) ha) (pow_ne_zero _ ht) e

open scoped Classical

def orient (A t : Qbar) : Qbar := if F A t = 0 then t else t⁻¹

theorem same (σ : Qbar →+* Qbar) (A t : Qbar) (hs : σ A=A) :
    σ (orient A t) = orient A (σ t) := by
  have he : F A (σ t)=0 ↔ F A t=0 := by
    have h : σ (F A t) = F A (σ t) := by rw [face_map,hs]
    rw [← h]
    exact map_eq_zero_iff σ σ.injective
  by_cases h : F A t = 0
  · rw [orient,ite_eq_left h,orient,ite_eq_left (he.mpr h)]
  rw [orient,ite_eq_right h,map_inv₀,orient,ite_eq_right (mt he.mp h)]

theorem changed (σ : Qbar →+* Qbar) (A t : Qbar)
    (ha : A ≠ 0) (ht : t ≠ 0)
    (hs : σ A= -A) (hz : F A t * F (-A) t = 0) :
    (σ (orient A t))⁻¹ = orient A (σ t) := by
  have he : F A (σ t)=0 ↔ F (-A) t=0 := by
    have h : σ (F (-A) t) = F A (σ t) := by
      rw [face_map,map_neg,hs,neg_neg]
    rw [← h]
    exact map_eq_zero_iff σ σ.injective
  by_cases h : F A t = 0
  · rw [orient,ite_eq_left h,orient,ite_eq_right (mt he.mp (separate ha ht h))]
  rw [orient,ite_eq_right h,map_inv₀,inv_inv,orient,ite_eq_left (he.mpr ((mul_eq_zero.mp hz).resolve_left h))]


def Fits (w v : Fin 4 → Qbar) (ω : Qbar) : Prop :=
    ∃ R : Finset Qbar, R.card ≤ 8 ∧ inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧
      (∀ i, pair w v i ∈ R ∨ (pair w v i)⁻¹ ∈ R)

theorem frame_sign (h : Factored Y w) (h' : Factored (-Y) v) (hy : Y^2=(B:Qbar))
    (h1 : B ≠ 1) (hn : Y ≠ 0) (ω : Qbar)
    (act : ∀ σ : Qbar →+* Qbar, (σ ω=ω → σ Y=Y) ∧ (σ ω≠ω → σ Y= -Y)) :
    Fits w v ω := by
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
  have roots (i) : F Y (t i) * F (-Y) (t i) = 0 := by
    rcases i with ⟨_ | _,j⟩
    · exact mul_eq_zero_of_right _ (h'.root j)
    · exact mul_eq_zero_of_left (h.root j) _
  let R := Finset.univ.image fun i => orient Y (t i)
  have mem (i) : orient Y (t i) ∈ R := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  refine ⟨R,Finset.card_image_le.trans (by simp),?_,?_,?_⟩
  · intro x hx σ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,eq⟩ := perm σ i
    constructor
    · intro he
      rw [same σ _ _ ((act σ).1 he),eq]
      exact mem j
    · intro he
      rw [changed σ _ _ hn (pair_nz h h' i) ((act σ).2 he) (roots i),eq]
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

theorem frame_three (h : Factored Y w) (h' : Factored (-Y) v) (hy : Y^2=(B:Qbar))
    (h1 : B ≠ 1) (h0 : B ≠ 0) {l : ℕ} (hb : (B:Qbar)= -3*(l:Qbar)^2)
    (ω : Qbar) (hw : hex.Root ω) : Fits w v ω := by
  have e : ω^2+ω+1=0 := by simpa [Root,Shape.e] using hw
  have a : Y=(l:Qbar)*(2*ω+1) ∨ Y= -((l:Qbar)*(2*ω+1)) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [hy,hb]
    linear_combination -4*(l:Qbar)^2 * e
  have hn : Y≠0 := by
    intro hY
    rw [hY,zero_pow (by decide)] at hy
    exact h0 (by exact_mod_cast hy.symm)
  apply frame_sign h h' hy h1 hn ω
  intro σ
  constructor
  · intro f
    rcases a with k|k <;> rw [k] <;> simp [f,map_ofNat]
  · intro f
    have k := Split366.root_action ω hw σ f
    rcases a with z|z <;> rw [z] <;> simp only [map_neg,map_mul,map_natCast,k,mul_neg]

end
end Class366
#print axioms Class366.face_map
#print axioms Class366.separate
#print axioms Class366.same
#print axioms Class366.changed
#print axioms Class366.frame_sign
#print axioms Class366.frame_three
