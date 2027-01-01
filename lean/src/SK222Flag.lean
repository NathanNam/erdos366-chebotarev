import SK221Frames

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open OAI.NumberTheory.Beal.NeutralSubstitution Real
variable (T : Family E) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
theorem flagMove222 {s ρ : ℝ} (hs : 0 ≤ s) (hr : 1 ≤ ρ) (p : Nat.Primes)
    (v : PPlace E p.val) (hw : 0 ≤ (T p v).w) {c : E}
    (hc : v.val.abv c ≤ exp (-(s * ((ρ-1)*ρ*((T p v).w/2)) * log p.val)))
    {z : Row E} (hz : (weighted221 T σ p v s ρ).Contains v.val z) :
    (weighted221 T σ p v (ρ*s) ρ).Contains v.val (c • z) := by
  let w := (T p v).w * log p.val
  have hw' : 0 ≤ w := mul_nonneg hw (log_natCast_nonneg _)
  have hρ : 0 ≤ ρ := zero_le_one.trans hr
  have hbase : w/2 ≤ ρ*(w/2) := le_mul_of_one_le_left (by positivity) hr
  have hstep (u : ℝ) (hu : -(ρ*(w/2)) ≤ u) :
      -(s * ((ρ-1)*ρ*((T p v).w/2)) * log p.val) + s*u ≤ ρ*s*u := by
    have h := mul_le_mul_of_nonneg_left hu (mul_nonneg hs (sub_nonneg.mpr hr))
    dsimp only [w] at h
    linarith only [h]
  obtain ⟨a,ha,rfl⟩ := hz
  refine ⟨fun i => c * a i, ?_, ?_⟩
  · intro i
    rw [map_mul]
    refine (mul_le_mul hc (ha i) (v.val.abv.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    fin_cases i
    · change _ + s * min (w/2) (ρ*(w/2)) ≤ ρ*s * min (w/2) (ρ*(w/2))
      apply hstep
      exact le_min (by linarith only [hbase,hw']) (by linarith only [hbase,hw'])
    · change _ + s * min (-w/2) (ρ*(-w/2)) ≤ ρ*s * min (-w/2) (ρ*(-w/2))
      apply hstep
      exact le_min (by linarith only [hbase]) (by linarith)
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul c (a i) _ |>.symm

omit [IsGalois ℚ E] in
theorem smallInt222 (v : FinPlace E) (k : ℕ) : v.abv (k:E) ≤ 1 := by
  simpa using v.abv_le_one (k : 𝓞 E)

omit [IsGalois ℚ E] in
theorem primePower222 (p : Nat.Primes) (v : PPlace E p.val)
    (q k : ℕ) (hd : p.val ∣ q) :
    v.val.abv ((q:E)^k) ≤ exp (-((k:ℝ) * log p.val)) := by
  have hp : v.val.abv (p.val:E) = (p.val:ℝ)⁻¹ := by
    simpa only [v.property] using v.val.abv_resPrime
  rw [map_pow,exp_neg,exp_nat_mul,exp_log (Nat.cast_pos.mpr p.property.pos),← inv_pow,← hp]
  apply pow_le_pow_left₀ (v.val.abv.nonneg _)
  obtain ⟨a,rfl⟩ := hd
  rw [Nat.cast_mul,map_mul]
  exact mul_le_of_le_one_right (v.val.abv.nonneg _) (smallInt222 v.val _)

omit [IsGalois ℚ E] in
/-- Fixed data for a carry through all nonzero flags. -/
theorem flagBase222 (hT : Wdata x y T) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ p : Nat.Primes, ∀ v : PPlace E p.val,
      (T p v).w ≠ 0 → p.val ∣ q ∧ (T p v).w/2 ≤ B := by
  obtain ⟨S,hS⟩ := hT.2
  let b := fun p : Nat.Primes => ∑ v : PPlace E p.val, (T p v).w/2
  have hw (p : Nat.Primes) (v : PPlace E p.val) : 0 ≤ (T p v).w/2 :=
    div_nonneg (hT.1 p v).2.1 zero_le_two
  have hb (p : Nat.Primes) : 0 ≤ b p := Finset.sum_nonneg fun v _ => hw p v
  refine ⟨∏ p ∈ S, p.val, Nat.succ_le_of_lt (Finset.prod_pos (fun p _ => p.property.pos)),
    ∑ p ∈ S, b p, Finset.sum_nonneg (fun p _ => hb p), ?_⟩
  intro p v hn
  have hp : p ∈ S := by by_contra h; exact hn (hS p h v)
  refine ⟨Finset.dvd_prod_of_mem (fun p : Nat.Primes => p.val) hp, ?_⟩
  exact (Finset.single_le_sum (f := fun w : PPlace E p.val => (T p w).w/2)
    (fun w _ => hw p w) (Finset.mem_univ v)).trans
      (Finset.single_le_sum (f := b) (fun r _ => hb r) hp)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flagMove222
#print axioms Erdos366.Skeleton.Neutral.smallInt222
#print axioms Erdos366.Skeleton.Neutral.primePower222
#print axioms Erdos366.Skeleton.Neutral.flagBase222
