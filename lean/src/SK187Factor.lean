import SK175Selected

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

open WindowPrice
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

variable {K I : Type} [Fintype K] [Fintype I] {N : ℕ}

/-- One coordinate of a full word. Equal sums over the letters give
equal sums over all words in any enumeration, without a separate
hypothesis on the distribution of letters. -/
theorem wordSum187 (word : Fin N ≃ (K → I)) (k : K) (f g : I → ℝ)
    (h : ∑ i, f i = ∑ i, g i) :
    ∑ a, f (word a k) = ∑ a, g (word a k) := by
  let e := word.trans (Equiv.funSplitAt k I)
  refine Eq.trans (e.sum_comp (fun x => f x.1)) ?_
  refine Eq.trans ?_ (e.sum_comp (fun x => g x.1)).symm
  rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun _ _ => h

def commonWidth187 (E : Type) [Field E] [NumberField E]
    (pr : Finset Nat.Primes) (l : ℕ) (word : Fin N ≃ (K → I)) (W₀ : ℝ)
    (w : K → I → ℝ) (a : Fin N) : ℝ :=
  (Module.finrank ℚ E : ℝ) * (W₀ - Real.log (modulus pr l)) + ∑ k, w k (word a k)

/-- The other factors through the words α. Each factor is used only
via its own sum identity, before averaging over words. The offset
from the prefix is counted once for every α. -/
theorem factorFee187 {C : Type} [Fintype C] (r : Readings E C G)
    (pr : Finset Nat.Primes) (l : ℕ) (word : Fin r.A ≃ (K → I))
    (W₀ D₀ : ℝ) (Z : Finset I) (w : K → I → ℝ)
    (hw : ∀ a, r.width a = W₀ + ∑ k, if word a k ∈ Z then -D₀ else 0)
    (hsum : ∀ k, ∑ i, w k i = -(Module.finrank ℚ E : ℝ) * D₀ * Z.card) :
    ∑ a, commonWidth187 E pr l word W₀ w a = (r.A:ℝ) * fee r pr l := by
  let z (i : I) := if i ∈ Z then -D₀ else 0
  let e := (Module.finrank ℚ E : ℝ)
  have hz (k : K) : ∑ i, w k i = ∑ i, e * z i := by
    rw [hsum,← Finset.mul_sum]
    unfold z e
    rw [Finset.sum_ite_mem_eq,Finset.sum_const,nsmul_eq_mul]
    ring
  have he : ∑ a, ∑ k, w k (word a k) = e * ∑ a, ∑ k, z (word a k) := by
    rw [Finset.sum_comm,Finset.sum_comm (f := fun a k => z (word a k)),Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact wordSum187 word k (w k) (fun i => e * z i) (hz k)
  have hr : ∑ a, r.width a = (r.A:ℝ) * W₀ + ∑ a, ∑ k, z (word a k) := by
    simp only [hw,z,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
  have hA : (r.A:ℝ) ≠ 0 := (Nat.cast_pos.mpr r.many).ne'
  unfold commonWidth187 fee
  rw [Finset.sum_add_distrib,he,hr,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  unfold e
  field_simp
  ring

/-- A common basal depth may depend on α. It cancels at that α
because the selected factor has the same total after changing basis. -/
theorem cancelLevel187 {J : Type} [Fintype J] (old next h : J → ℝ)
    (hs : ∑ i, old i = ∑ i, next i) (c t : ℝ) :
    ∑ j, ((t + h j) * (c + next j) - t * (c + old j)) =
      ∑ j, h j * (c + next j) := by
  simp only [Finset.sum_sub_distrib,add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [hs]
  ring

theorem avgLevel187 {J : Type} [Fintype J] (old next h : J → ℝ)
    (hs : ∑ i, old i = ∑ i, next i) (c t : Fin N → ℝ) (b : ℝ)
    (hc : ∑ a, c a = (N:ℝ) * b) (hN : 0 < N) :
    (∑ a, ∑ j, ((t a + h j) * (c a + next j) - t a * (c a + old j))) / N =
      ∑ j, h j * (b + next j) := by
  simp_rw [cancelLevel187 old next h hs]
  rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,hc,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,div_eq_iff (by positivity : (N:ℝ) ≠ 0)]
  ring

def selectedWidth187 (p₀ : ℕ → ℕ) (G : ℕ) (M : Rows d) (j : Fin (Count d)) : ℝ :=
  gamma M (factors (scaledMass d) (reserveDepth d p₀ G)) (· < ·) j - deduction d M j

/-- Spectral 10998–11009, on the retained alphabet. The differences
are in system normalization, summing the retained rows and averaging
only over α. No restriction on the order or sign of h is needed here.
The hypotheses are the actual width formula and factor sums. -/
theorem factor187 (r : Readings E (Alphabet d) G)
    (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) (l : ℕ) (M : Rows d)
    (h : Fin (Count d) → ℝ) (word : Fin r.A ≃ (K → I)) (W₀ : ℝ)
    (Z : Finset I) (w : K → I → ℝ) (old : Fin (Count d) → ℝ)
    (hw : ∀ a, r.width a = W₀ + ∑ k,
      if word a k ∈ Z then -reserveDepth d p₀ G else 0)
    (hsum : ∀ k, ∑ i, w k i = -(Module.finrank ℚ E : ℝ) * reserveDepth d p₀ G * Z.card)
    (hbase : ∑ j, old j = ∑ j, selectedWidth187 d p₀ G M j) :
    (∑ a, ∑ j,
      ((r.floor a + h j) * (commonWidth187 E pr l word W₀ w a + selectedWidth187 d p₀ G M j)
        - r.floor a * (commonWidth187 E pr l word W₀ w a + old j))) / r.A =
      prediction d r p₀ pr l M h := by
  refine (avgLevel187 old (selectedWidth187 d p₀ G M) h hbase
    (commonWidth187 E pr l word W₀ w) r.floor (fee r pr l)
    (factorFee187 r pr l word W₀ (reserveDepth d p₀ G) Z w hw hsum) r.many).trans ?_
  exact Finset.sum_congr rfl fun j _ => by rw [selectedWidth187,← add_sub_assoc]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.wordSum187
#print axioms Erdos366.Skeleton.Neutral.commonWidth187
#print axioms Erdos366.Skeleton.Neutral.factorFee187
#print axioms Erdos366.Skeleton.Neutral.cancelLevel187
#print axioms Erdos366.Skeleton.Neutral.avgLevel187
#print axioms Erdos366.Skeleton.Neutral.selectedWidth187
#print axioms Erdos366.Skeleton.Neutral.factor187
