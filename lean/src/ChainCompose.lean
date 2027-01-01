import ChainRealize

/-! A cut of a matrix product need not be the product of the cuts.
Here the row-change support makes every omitted summand zero. -/
namespace Global366.SlotEnergy.Component.Chain
open Matrix Finset Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
  {M N : Matrix I I K} {q o t : I → ℕ} {σ : K →+* ℂ}

def start (σ : K →+* ℂ) (q : I → ℕ) : Cert (1 : Matrix I I K) q q σ where
  e := Equiv.refl _
  C := 1
  orders _ := rfl
  support i j h := by rw [Matrix.one_apply,ite_eq_right (ne_of_apply_ne q h.ne.symm)]
  lead i j _ := by rw [one_mul,Matrix.one_apply]
  built k := by
    apply Built.upper
    · intro i j h
      have hj : j.val < i.val := h
      simp [cut,hj.ne']
    · intro i
      simp [cut]

namespace Cert
variable (D : Cert M q o σ) (E : Cert N o t σ)

theorem product_cut (k : ℕ) :
    cut (E.C * D.C) t k (E.e.trans D.e) =
      cut E.C t k E.e * (cut D.C o k D.e).reindex
        (E.activeEquiv k).symm (E.activeEquiv k).symm := by
  ext i j
  have he := Fintype.sum_subtype_add_sum_subtype (fun r => k ≤ o r)
    (fun r => E.C i.val r * D.C r (D.e (E.e j.val)))
  have hz : (∑ r : {r // ¬ k ≤ o r},
      E.C i.val r.val * D.C r.val (D.e (E.e j.val))) = 0 := by
    apply sum_eq_zero
    intro r _
    rw [E.support _ _ ((lt_of_not_ge r.property).trans_le i.property),zero_mul]
  rw [hz,add_zero] at he
  change (E.C * D.C) i.val (D.e (E.e j.val)) = _
  rw [Matrix.mul_apply,← he,Matrix.mul_apply]
  exact (Equiv.sum_comp (E.activeEquiv k)
    (fun r => E.C i.val r.val * D.C r.val (D.e (E.e j.val)))).symm

theorem product_built (k : ℕ) :
    Built ((cut (E.C * D.C) t k (E.e.trans D.e)).map σ) := by
  rw [D.product_cut E,Matrix.map_mul]
  exact Built.product (E.built k)
    ((D.built k).reorder (E.activeEquiv k).symm (E.activeEquiv k).symm)

def compose (h : ∀ r s, r ≤ s → (E.C * (D.C*M) * N) r s = if r = s then 1 else 0) :
    Cert (M*N) q t σ where
  e := E.e.trans D.e
  C := E.C * D.C
  orders i := (E.orders i).trans (D.orders (E.e i))
  support i j hij := by
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro r _
    rcases lt_or_ge (o r) (t i) with hl|hl
    · rw [E.support i r hl,zero_mul]
    · rw [D.support r j (hij.trans_le hl),mul_zero]
  built := D.product_built E
  lead r s hrs := by
    simpa only [Matrix.mul_assoc] using h r s hrs

end Cert
end
end Global366.SlotEnergy.Component.Chain
open Global366.SlotEnergy.Component.Chain
#print axioms start
#print axioms Cert.product_cut
#print axioms Cert.compose
