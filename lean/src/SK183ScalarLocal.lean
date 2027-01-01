import SK183ScalarQ

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Global366 Global366.SlotEnergy Erdos366.Skeleton.ShortRows
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}

/-- A pole of exact order q can be written with a coefficient of norm at
most one, in the completion at the prescribed place. -/
theorem scalarPole183 (p : Nat.Primes) (v : PPlace E p.val) (a : E) (q : ℕ)
    (ha : v.val.abv a ≤ (p.val : ℝ) ^ q) :
    ∃ z : v.place.Completion, ‖z‖ ≤ 1 ∧
      z / (p.val : v.place.Completion) ^ q = algebraMap E v.place.Completion a := by
  let A := algebraMap E v.place.Completion
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hp' : v.val.abv (p.val : E) = (p.val : ℝ)⁻¹ := by
    simpa only [v.property] using v.val.abv_resPrime
  have hN : ‖(p.val : v.place.Completion)‖ = (p.val : ℝ)⁻¹ := by
    rw [← map_natCast A,Place.norm_algebraMap]
    exact hp'
  have hn : (p.val : v.place.Completion) ≠ 0 :=
    norm_ne_zero_iff.mp (hN.trans_ne (inv_ne_zero hp.ne'))
  refine ⟨A a * (p.val : v.place.Completion) ^ q, ?_, mul_div_cancel_right₀ _ (pow_ne_zero q hn)⟩
  rw [norm_mul, norm_pow, hN, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hp q),
    one_mul, Place.norm_algebraMap]
  exact ha

variable (d : Presentation x y P S L n) (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

/-- Scalar leading entries are exactly one on active rows. The inactive
case needs a residual integral row and permits a zero coefficient. -/
theorem scalarLocal183 (s ρ : ℝ) (p : Nat.Primes) (v : PPlace E p.val)
    (a : E) (q : ℕ) (ha : v.val.abv a ≤ (p.val : ℝ) ^ q)
    (hq : ∀ m, resonant D s ρ p m →
        q = d.scalar i ((frob v.val)⁻¹ * σ) ((D.z m + D.z (m+1))/2))
    (hoff : (¬∃ m, resonant D s ρ p m) → q = 0) :
    localRows d T D (some i) σ s ρ p v (fun _ => a) := by
  dsimp only [localRows]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨l,hl⟩
    exact (hl (by simp [weight])).elim
  · intro m hm
    let g := (frob v.val)⁻¹ * σ
    let u := (D.z m + D.z (m+1))/2
    have hu : 0 < u := (bandPos183 D hm.1.le).trans (bandMid183 D hm.1).1
    have he : d.scalar i g u = q := (hq m hm).symm
    obtain ⟨z,hz,haz⟩ := scalarPole183 p v a q ha
    refine ⟨fun _ => z,fun _ => hz,fun l => ?_⟩
    let A := algebraMap E v.place.Completion
    change ‖A a - ∑ _ : Fin 1, (if d.scalar i g u = 0 then 0 else
      z * A (σ (d.rows.finalRows g u (.inr i) (.inr i))) /
        (p.val : v.place.Completion) ^ (d.scalar i g u))‖ ≤ 1
    rw [Fin.sum_univ_one]
    by_cases h : q = 0
    · rw [he, h, ite_eq_left rfl, sub_zero, Place.norm_algebraMap]
      rw [h,pow_zero] at ha
      exact ha
    · have h₁ := d.form.scalar g u hu i (he.symm ▸ Nat.pos_of_ne_zero h)
      rw [he,ite_eq_right h,h₁,map_one,map_one,mul_one,haz,sub_self,norm_zero]
      exact zero_le_one
  · intro _ h _
    simpa only [hoff h,pow_zero] using ha

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scalarPole183
#print axioms Erdos366.Skeleton.Neutral.scalarLocal183
