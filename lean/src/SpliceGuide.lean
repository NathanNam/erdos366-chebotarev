import PaceEnd

/-! The certificate can be read in any linear order refining the priority. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
variable {I K : Type} [Fintype I] [Field K] {σ : K →+* ℂ}
  {M N : Matrix I I K} {p r q o t : I → ℕ}

structure Guide (M : Matrix I I K) (q o p : I → ℕ) (σ : K →+* ℂ) where
  e : Equiv.Perm I
  C : Matrix I I K
  orders : ∀ i, o i = q (e i)
  support : ∀ i j, q j < o i → C i j = 0
  built : ∀ k, Built ((Chain.cut C o k e).map σ)
  lead : ∀ i j, p i ≤ p j → (C*M) i j = if i = j then 1 else 0

namespace Guide
variable (D : Guide M q o p σ)

def code (p : I → ℕ) (i : I) := p i * Fintype.card I + (Fintype.equivFin I i).val

theorem code_le {i j : I} (h : code p i ≤ code p j) : p i ≤ p j := by
  by_contra! hh
  have hl := Nat.mul_le_mul_right (Fintype.card I) (show p j + 1 ≤ p i from hh)
  rw [Nat.add_mul,one_mul] at hl
  unfold code at h
  omega

theorem code_inj (p : I → ℕ) : Function.Injective (code p) := by
  intro i j h
  have he := le_antisymm (code_le h.le) (code_le h.ge)
  unfold code at h
  rw [he] at h
  exact (Fintype.equivFin I).injective (Fin.ext (Nat.add_left_cancel h))

@[instance_reducible] def rankOrder (p : I → ℕ) := LinearOrder.lift' (code p) (code_inj p)

def asCert :
    letI : LinearOrder I := rankOrder p
    Cert M q o σ := by
  let _ : LinearOrder I := rankOrder p
  refine ⟨D.e,D.C,D.orders,D.support,D.built,?_⟩
  intro i j hij
  refine (D.lead i j (code_le hij)).trans ?_
  by_cases h : i=j <;> simp [h]

include D in
theorem minor (k : ℕ) (l : Active o k ≃ Active q k) :
    Built ((M.submatrix (fun i => (l i).val) (fun i : Active o k => i.val)).map σ) :=
  by
    let _ : LinearOrder I := rankOrder p
    exact D.asCert.built_minor k l

include D in
theorem adapted (H : Matrix I I K) (hb : ∀ i j, p i ≠ p j → H i j = 0)
    (hd : H.det ≠ 0) :
    Adapted p (M*H).row q H.row o := by
  let _ : LinearOrder I := rankOrder p
  apply D.asCert.adapted_block _ hb
  · convert hd using 2
  · intro i j h
    refine (D.lead i j h).trans ?_
    by_cases he : i=j <;> simp [he]

theorem one_swap {T : Type} (d e : DecidableEq T) :
    @One.one (Matrix T T ℂ) (@Matrix.one T ℂ d _ _) =
    @One.one (Matrix T T ℂ) (@Matrix.one T ℂ e _ _) := by
  rw [Subsingleton.elim d e]

def identity (p q : I → ℕ) (σ : K →+* ℂ) : Guide (1 : Matrix I I K) q q p σ where
  e := Equiv.refl _
  C := 1
  orders _ := rfl
  support i j h := by rw [Matrix.one_apply,ite_eq_right (ne_of_apply_ne q h.ne.symm)]
  built k := by
    have he : ((Chain.cut (1 : Matrix I I K) q k (Equiv.refl _)).map σ) = 1 := by
      ext i j
      simp [Chain.cut,Matrix.one_apply,Subtype.ext_iff,apply_ite σ]
    rw [he]
    apply Built.orthogonal
    simp
    exact one_swap _ _
  lead i j _ := by rw [one_mul,Matrix.one_apply]
end Guide
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Guide.asCert
#print axioms Guide.minor
#print axioms Guide.adapted
#print axioms Guide.identity
