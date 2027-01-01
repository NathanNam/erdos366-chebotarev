import SpliceGuide

/-! Strictly lower terms stay strictly lower after a split. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
variable {I K : Type} [Fintype I] [Field K] {σ : K →+* ℂ}
  {M N : Matrix I I K} {p r q o t : I → ℕ}

def Internal (p : I → ℕ) (M : Matrix I I K) :=
  ∀ i j, p i ≠ p j → M i j = 0

namespace Guide
variable (D : Guide M q o p σ) (E : Guide N o t r σ)

def activeEquiv (k : ℕ) : Active o k ≃ Active q k :=
  D.e.subtypeEquiv fun i => by rw [D.orders]

theorem product_cut (k : ℕ) :
    cut (E.C * D.C) t k (E.e.trans D.e) =
      cut E.C t k E.e * (cut D.C o k D.e).reindex
        (E.activeEquiv k).symm (E.activeEquiv k).symm := by
  ext i j
  have he := Fintype.sum_subtype_add_sum_subtype (fun r => k ≤ o r)
    (fun r => E.C i.val r * D.C r (D.e (E.e j.val)))
  have hz : (∑ r : {r // ¬ k ≤ o r},
      E.C i.val r.val * D.C r.val (D.e (E.e j.val))) = 0 := by
    apply Finset.sum_eq_zero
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

theorem untouched (hc : Internal p E.C) (hn : Internal p N)
    (i j : I) (h : p i ≤ p j) :
    (E.C * D.C * (M*N)) i j = (E.C * N) i j := by
  have he (l : I) (hl : p l = p j) : (E.C * (D.C*M)) i l = E.C i l := by
    rw [Matrix.mul_apply,Finset.sum_eq_single l]
    · rw [D.lead l l le_rfl,ite_eq_left rfl,mul_one]
    · intro u _ hu
      by_cases hi : p i = p u
      · rw [D.lead u l (by omega),ite_eq_right hu,mul_zero]
      · rw [hc i u hi,zero_mul]
    · simp
  rw [← Matrix.mul_assoc,Matrix.mul_assoc E.C D.C M,Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : p l = p j
  · rw [he l hl]
  · rw [hn l j hl,mul_zero,mul_zero]

def act (hr : ∀ i j, r i ≤ r j → p i ≤ p j)
    (hc : Internal p E.C) (hn : Internal p N) :
    Guide (M*N) q t r σ where
  e := E.e.trans D.e
  C := E.C * D.C
  orders i := (E.orders i).trans (D.orders (E.e i))
  support i j h := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    rcases lt_or_ge (o l) (t i) with hl|hl
    · rw [E.support i l hl,zero_mul]
    · rw [D.support l j (h.trans_le hl),mul_zero]

  built := D.product_built E
  lead i j h := (D.untouched E hc hn i j (hr i j h)).trans (E.lead i j h)
end Guide
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Guide.untouched
#print axioms Guide.act
