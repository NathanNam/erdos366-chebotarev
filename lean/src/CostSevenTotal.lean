import SixResidual

/-! Separate the contributions of the three classes of short lines at
a prime, then bound the total contact of the six lines of form seven. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes} {x y : E}
  {S : Finset Nat.Primes} {T : Family E}

theorem cost_seven_card : (shortList.filter (fun f => f.form = 7)).card = 6 := by
  let row := fun f : Flag => (f.i,f.j)
  have spec (r : ↥shortLines) : row (shortRepresentative r.val r.prop) = r.val :=
    (shortLines_realized r.val r.prop).choose_spec.1
  have he : (shortLines.filter (fun r => lineForm r = 7)).card = 6 := by decide +kernel
  rw [← he]
  apply card_bij (fun f _ => row f)
  · intro f hf
    obtain ⟨hf,h7⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨?_,h7⟩
    obtain ⟨r,_,rfl⟩ := mem_image.mp hf
    rw [spec]
    exact r.prop
  · intro f hf g hg h
    obtain ⟨r,_,rfl⟩ := mem_image.mp (mem_filter.mp hf).1
    obtain ⟨s,_,rfl⟩ := mem_image.mp (mem_filter.mp hg).1
    rw [spec,spec] at h
    cases Subtype.ext h
    rfl
  · intro r hr
    obtain ⟨hr,h7⟩ := mem_filter.mp hr
    let q : ↥shortLines := ⟨r,hr⟩
    refine ⟨_,mem_filter.mpr ⟨mem_image.mpr ⟨q,mem_attach ..,rfl⟩,?_⟩,spec q⟩
    change lineForm (row (shortRepresentative q.val q.prop)) = 7
    rw [spec]
    exact h7

theorem cost_total_seven (hn : Nonrational x y) (S : Finset Nat.Primes) :
    (∑ p ∈ S, partAt 7 x y p) ≤ 6 * (projective x y + 1.05) := by
  unfold partAt
  rw [sum_comm]
  have h (f : Flag) (hf : f ∈ shortList.filter (fun f => f.form = 7)) :
      contactSum S f x y ≤ projective x y + 1.05 := by
    rw [add_comm]
    exact (contact_le hn S f).trans
      (add_le_add (short_height f (shortList_low f (mem_filter.mp hf).1)) le_rfl)
  have hh := sum_le_sum h
  rw [sum_const,cost_seven_card,nsmul_eq_mul,Nat.cast_ofNat] at hh
  exact hh

theorem cost_prime_separate (hn : Nonrational x y) (ht : admissible S x y T) (hp : p ∈ S) :
    netAt T p ≤ Cprime p + 0.41021 * partAt 1 x y p + 0.19961 * partAt 3 x y p +
      0.07243 * partAt 7 x y p := by
  have eq : (∑ f ∈ shortList, rate f * detAt f x y p) =
      0.41021 * partAt 1 x y p + 0.19961 * partAt 3 x y p + 0.07243 * partAt 7 x y p := by
    unfold partAt
    rw [mul_sum,mul_sum,mul_sum,sum_filter,sum_filter,sum_filter,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro f hf
    rcases shortFlag _ (shortList_low f hf) with h|h|h <;> simp [rate,h]
  have h := prime_mixed hn ht (short_covers ht) hp
  rw [eq,← add_assoc,← add_assoc] at h
  exact h

end
end Global366
#print axioms Global366.cost_seven_card
#print axioms Global366.cost_total_seven
#print axioms Global366.cost_prime_separate
