import SK183ScalarRun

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



section
variable {R : Type} [Field R] (φ : AbsoluteValue R ℝ) (hφ : IsNonarchimedean φ)
include hφ

/-- The natural binomial multiplicity contributes no local loss. -/
theorem ultraTerm199 (r k : ℕ) {a b : R} {A B : ℝ} (ha : φ a ≤ A) (hb : φ b ≤ B) :
    φ (a^k * b^(r-k) * r.choose k) ≤ A^k * B^(r-k) := by
  rw [map_mul]
  apply (mul_le_of_le_one_right (φ.nonneg _)
    (hφ.apply_natCast_le_one (map_zero_le φ 1) (map_one φ))).trans
  rw [map_mul,map_pow,map_pow]
  exact mul_le_mul (pow_le_pow_left₀ (φ.nonneg _) ha k)
    (pow_le_pow_left₀ (φ.nonneg _) hb (r-k)) (pow_nonneg (φ.nonneg _) _)
    (pow_nonneg ((φ.nonneg a).trans ha) _)

/-- Each surviving product in column j has j first coefficients and n−j
second coefficients. The ultrametric inequality preserves this bound even
when some coefficients vanish. -/
theorem ultra199 (i j : Fin (n+1)) {a b c d : R} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : φ a ≤ A) (hb : φ b ≤ B)
    (hc : φ c ≤ A) (hd : φ d ≤ B) :
    φ (SymStep.entry n i.val j.val a b c d) ≤ A^j.val * B^(n-j.val) := by
  unfold SymStep.entry
  apply (hφ.apply_sum_le_sup Finset.nonempty_range_add_one).trans
  rw [Finset.sup'_le_iff]
  intro h hh
  apply (hφ.apply_sum_le_sup Finset.nonempty_range_add_one).trans
  rw [Finset.sup'_le_iff]
  intro k hk
  split
  next he =>
    rw [map_mul]
    apply (mul_le_mul (ultraTerm199 φ hφ i.val h ha hb)
      (ultraTerm199 φ hφ (n-i.val) k hc hd) (φ.nonneg _)
      (mul_nonneg (pow_nonneg hA _) (pow_nonneg hB _))).trans
    have hh' := Finset.mem_range.mp hh
    have hk' := Finset.mem_range.mp hk
    have e : i.val - h + (n - i.val - k) = n - j.val := by omega
    rw [mul_mul_mul_comm,← pow_add,← pow_add,e,he]
  next =>
    rw [map_zero]
    exact mul_nonneg (pow_nonneg hA _) (pow_nonneg hB _)

end

omit [IsGalois ℚ E] in
theorem ultraAbv199 (v : FinPlace E) (i j : Fin (n+1)) {a b c d : E} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : v.abv a ≤ A) (hb : v.abv b ≤ B)
    (hc : v.abv c ≤ A) (hd : v.abv d ≤ B) :
    v.abv (SymStep.entry n i.val j.val a b c d) ≤ A^j.val * B^(n-j.val) :=
  ultra199 v.abv v.isNonarchimedean i j hA hB ha hb hc hd

omit [IsGalois ℚ E] in
theorem ultraCompletion199 (v : FinPlace E) (i j : Fin (n+1))
    {a b c d : v.place.Completion} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hc : ‖c‖ ≤ A) (hd : ‖d‖ ≤ B) :
    ‖SymStep.entry n i.val j.val a b c d‖ ≤ A^j.val * B^(n-j.val) :=
  ultra199 (NormedField.toAbsoluteValue v.place.Completion)
    IsUltrametricDist.isNonarchimedean_norm i j hA hB ha hb hc hd

/-- Both endpoints of the band apply simultaneously. No sign condition on
the weight or on the second endpoint is needed. -/
theorem ultraBand199 (j : Fin (n+1)) (w ρ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (s * min (w/2) (ρ*(w/2))) ^ j.val *
      Real.exp (s * min (-w/2) (ρ*(-w/2))) ^ (n-j.val) ≤
    Real.exp (s * min (w*((j.val:ℝ)-(n:ℝ)/2)) (ρ*(w*((j.val:ℝ)-(n:ℝ)/2)))) := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp,
    Nat.cast_sub (Nat.lt_succ_iff.mp j.isLt)]
  let A := min (w/2) (ρ*(w/2))
  let B := min (-w/2) (ρ*(-w/2))
  have H (a b : ℝ) (ha : A ≤ a) (hb : B ≤ b) :
      (j.val:ℝ)*A + ((n:ℝ)-j.val)*B ≤ (j.val:ℝ)*a + ((n:ℝ)-j.val)*b := by
    have hn : (j.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    exact add_le_add (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hn))
  calc
    _ = s * ((j.val:ℝ)*A + ((n:ℝ)-j.val)*B) := by unfold A B; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hs
      refine le_min ((H _ _ (min_le_left _ _) (min_le_left _ _)).trans ?_)
        ((H _ _ (min_le_right _ _) (min_le_right _ _)).trans ?_)
      · exact le_of_eq (by ring)
      · exact le_of_eq (by ring)

omit [IsGalois ℚ E] in
theorem ultraFlag199 (v : FinPlace E) (i j : Fin (n+1)) {a b c d : E} {s w ρ : ℝ}
    (hs : 0 ≤ s)
    (ha : v.abv a ≤ Real.exp (s * min (w/2) (ρ*(w/2))))
    (hb : v.abv b ≤ Real.exp (s * min (-w/2) (ρ*(-w/2))))
    (hc : v.abv c ≤ Real.exp (s * min (w/2) (ρ*(w/2))))
    (hd : v.abv d ≤ Real.exp (s * min (-w/2) (ρ*(-w/2)))) :
    v.abv (SymStep.entry n i.val j.val a b c d) ≤
      Real.exp (s * min (w*((j.val:ℝ)-(n:ℝ)/2)) (ρ*(w*((j.val:ℝ)-(n:ℝ)/2)))) :=
  (ultraAbv199 v i j (Real.exp_pos _).le (Real.exp_pos _).le ha hb hc hd).trans
    (ultraBand199 j w ρ hs)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ultraTerm199
#print axioms Erdos366.Skeleton.Neutral.ultra199
#print axioms Erdos366.Skeleton.Neutral.ultraAbv199
#print axioms Erdos366.Skeleton.Neutral.ultraCompletion199
#print axioms Erdos366.Skeleton.Neutral.ultraBand199
#print axioms Erdos366.Skeleton.Neutral.ultraFlag199
