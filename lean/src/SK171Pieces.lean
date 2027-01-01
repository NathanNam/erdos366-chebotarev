import SK171Tiles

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

variable (i : ↥d.positiveMass)

omit [IsGalois ℚ E] in
/-- Two positive tiles at the same embedding cannot share a frequency.
In particular, a grid point belongs to at most the tile on its right. -/
theorem tilePieces (w : FinPlace E) :
    Erdos366.Scalar.Pieces (v := w) (tileBands d i w.resPrime) (tileAut d i) := by
  intro j k hg t hj hk
  apply Subtype.ext
  refine Prod.ext hg (Fin.ext ?_)
  change d.mesh.z j.val.2.val ≤ t ∧ t < d.mesh.z (j.val.2.val+1) at hj
  change d.mesh.z k.val.2.val ≤ t ∧ t < d.mesh.z (k.val.2.val+1) at hk
  rcases lt_trichotomy j.val.2.val k.val.2.val with h | h | h
  · exact ((hj.2.trans_le (d.mesh.increasing.monotoneOn
      j.val.2.isLt k.val.2.isLt.le h)).not_ge hk.1).elim
  · exact h
  · exact ((hk.2.trans_le (d.mesh.increasing.monotoneOn
      k.val.2.isLt j.val.2.isLt.le h)).not_ge hj.1).elim

/-- Exactly one factor of the product contributes at the chosen place. -/
theorem modulusVal (pr : Finset Nat.Primes) (hp : p ∈ pr) (l : ℕ) :
    Erdos366.Scalar.valP p (modulus pr l) = (l:ℝ) * Real.log p.val := by
  have hn : ‖(p.val:ℂ_[p])‖ = (p.val:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p])]
    exact (PadicComplex.norm_extends' p (p.val : ℚ_[p])).trans Padic.norm_p
  rw [Erdos366.Scalar.valP, modulus, Nat.cast_pow, norm_pow, Nat.cast_prod, norm_prod,
    Finset.prod_eq_single_of_mem p hp, hn, Real.log_pow, Real.log_inv, mul_neg, neg_neg]
  intro q _ hq
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p])]
  exact (PadicComplex.norm_extends' p (q.val : ℚ_[p])).trans
    (Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes p.prop q.prop).mpr
      (fun he => hq (Subtype.ext he.symm))))

/-- One scale suffices for the whole range of prefix exponents. -/
theorem prefixDepth (C : ℝ) (hC : 0 < C) :
    ∀ᶠ g : ℕ in atTop, ∀ l : ℕ, l ≤ g^40 →
      C * (1 + (l:ℝ) * Real.log p.val) < (g:ℝ)^60 := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  have hs := Real.log_pos hp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (C * (1 + Real.log p.val))),eventually_ge_atTop 1] with g hg hg1
  have h1 : (1:ℝ) ≤ g := by exact_mod_cast hg1
  intro l hl
  have h2 : (l:ℝ) ≤ (g:ℝ)^40 := by exact_mod_cast hl
  calc
    _ ≤ C * ((g:ℝ)^40 + (g:ℝ)^40 * Real.log p.val) :=
      mul_le_mul_of_nonneg_left (add_le_add (one_le_pow₀ h1)
        (mul_le_mul_of_nonneg_right h2 hs.le)) hC.le
    _ = C * (1 + Real.log p.val) * (g:ℝ)^40 := by ring
    _ < (g:ℝ) * (g:ℝ)^40 := mul_lt_mul_of_pos_right hg (pow_pos (zero_lt_one.trans_le h1) _)
    _ = (g:ℝ)^41 := (pow_succ' _ 40).symm
    _ ≤ (g:ℝ)^60 := pow_le_pow_right₀ h1 (by decide)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tilePieces
#print axioms Erdos366.Skeleton.Neutral.modulusVal
#print axioms Erdos366.Skeleton.Neutral.prefixDepth
