import SK1594Retain
import SK179Match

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


open Erdos366.BatchGate Erdos366.RingGate
open Finset
omit [IsGalois ℚ E]
variable {N : ℕ}

theorem annihilates1653 (v : FinPlace E) (R : Matrix (Fin N) (Fin N) (𝓞 E))
    {r : Fin N → rf186 v} (hr : r ∈ residueSubspace v R) (k : Fin N) :
    (∑ i, r i * residueMap v (R i k)) = 0 := by
  induction hr using Submodule.span_induction with
  | mem x hx => exact hx k
  | zero => simp
  | add x y _ _ h₁ h₂ =>
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,h₁,h₂,add_zero]
  | smul a x _ hx =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hx,mul_zero]

theorem pivot1653 (R : Matrix (Fin N) (Fin N) (𝓞 E))
    (q : Fin N → ℕ) (hq : admissiblePrimes E G q)
    (ht : ∀ i k, i < k → R i k = 0) (hd : ∀ i, R i i = (q i : 𝓞 E))
    (j : Fin N) (v : PPlace E (q j)) : pivots (residueSubspace v.val R) = {j} := by
  have only_j (k : Fin N) (hk : k ∈ pivots (residueSubspace v.val R)) : k = j := by
    obtain ⟨r,hr,hk',hend⟩ := (mem_filter.mp hk).2
    have he := annihilates1653 v.val R hr k
    rw [sum_eq_single_of_mem k (mem_univ k)] at he
    · have h := (mul_eq_zero.mp he).resolve_left hk'
      rw [hd,map_natCast,zeroChar186,v.property] at h
      exact hq.1 ((Nat.prime_dvd_prime_iff_eq (hq.2 j).1 (hq.2 k).1).mp h).symm
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hi|hi
      · rw [ht i k hi,map_zero,mul_zero]
      · rw [hend i hi,zero_mul]
  apply Finset.ext
  intro k
  rw [mem_singleton]
  refine ⟨only_j k,?_⟩
  rintro rfl
  by_contra h
  let A := (residueMap v.val).mapMatrix R
  have hind : LinearIndependent (rf186 v.val) A.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro r hr i
    by_contra hi
    have hm : r ∈ residueSubspace v.val R := by
      apply Submodule.subset_span
      intro c
      have h₁ := congrFun hr c
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h₁
      exact h₁
    let s := univ.filter fun j => r j ≠ 0
    have hs : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
    obtain ⟨l,hl,hle⟩ := s.exists_max_image id hs
    have hl' : l ∈ pivots (residueSubspace v.val R) := by
      refine mem_filter.mpr ⟨mem_univ l,r,hm,(mem_filter.mp hl).2,?_⟩
      intro t ht'
      by_contra hne
      exact ht'.not_ge (hle t (mem_filter.mpr ⟨mem_univ t,hne⟩))
    exact h ((only_j l hl') ▸ hl')
  have hu : IsUnit A.det := by
    rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_rows_iff_isUnit]
    exact hind
  apply hu.ne_zero
  dsimp only [A]
  rw [← RingHom.map_det,fillDet186 R q ht hd,map_prod]
  apply prod_eq_zero (mem_univ k)
  rw [map_natCast,zeroChar186,v.property]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.annihilates1653
#print axioms Erdos366.Skeleton.Neutral.pivot1653
