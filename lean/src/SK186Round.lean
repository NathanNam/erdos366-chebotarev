import SK139DepthReverse
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import OAI.NumberTheory.Beal.Calibration.LatticeApproximation

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8400

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open InnerProductSpace
open scoped ComplexConjugate

variable {m : ℕ} {J : Type} [Fintype J]

/-- In the ordinary order, the residual of a row is that row plus a
combination of the strictly earlier rows. We keep an actual coefficient
on every index, including the diagonal and the zero upper part. -/
theorem residualCoefficients186 (r : Fin m → EuclideanSpace ℂ J) (i : Fin m) :
    ∃ c : Fin m → ℂ, (∀ j, i ≤ j → c j = if i = j then 1 else 0) ∧
      (∑ j, c j • r j) = gramSchmidt ℂ r i := by
  have hmem : r i - gramSchmidt ℂ r i ∈ Submodule.span ℂ
      (r '' (↑(Finset.Iio i) : Set (Fin m))) := by
    rw [Finset.coe_Iio,← span_gramSchmidt_Iio,gramSchmidt_def ℂ r i,sub_sub_cancel]
    simp_rw [Submodule.starProjection_singleton]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j,Finset.mem_Iio.mp hj,rfl⟩)
  obtain ⟨a,ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).mp hmem
  let d (j : Fin m) := if i = j then (1:ℂ) else 0
  let u (j : Fin m) := if j < i then a j else 0
  have hd : ∑ j, d j • r j = r i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [d]
    · intro j _ h
      simp [d,h.symm]
  have hu : ∑ j, u j • r j = r i - gramSchmidt ℂ r i := by
    rw [← ha,← Finset.sum_subset (Finset.subset_univ (Finset.Iio i))
      (f := fun j => u j • r j)]
    · exact Finset.sum_congr rfl fun j hj => by rw [show u j = a j from ite_eq_left (Finset.mem_Iio.mp hj)]
    · intro j _ hj
      rw [show u j = 0 from ite_eq_right (fun h => hj (Finset.mem_Iio.mpr h)),zero_smul]
  refine ⟨fun j => d j - u j,fun j hj => ?_,?_⟩
  · simp only [u,d,ite_eq_right hj.not_gt,sub_zero]
  · simp only [sub_smul,Finset.sum_sub_distrib,hd,hu,sub_sub_cancel]

/-- A residual with prescribed diagonal and vanishing upper part is
determined as a vector by orthogonality to the earlier rows. -/
theorem residualUnique186 (r : Fin m → EuclideanSpace ℂ J) (i : Fin m)
    (c : Fin m → ℂ) (hc : ∀ j, i ≤ j → c j = if i = j then 1 else 0)
    (ho : ∀ j, j < i → inner ℂ (∑ k, c k • r k) (r j) = 0) :
    (∑ j, c j • r j) = gramSchmidt ℂ r i := by
  obtain ⟨d,hd,he⟩ := residualCoefficients186 r i
  let z := (∑ j, c j • r j) - gramSchmidt ℂ r i
  have hz : z = ∑ j, (c j - d j) • r j := by
    simp only [z,sub_smul,Finset.sum_sub_distrib,he]
  have horth (j : Fin m) (hj : j < i) : inner ℂ z (r j) = 0 := by
    unfold z
    rw [inner_sub_left,ho j hj,gramSchmidt_inv_triangular ℂ r hj,sub_zero]
  have hz0 : inner ℂ z z = 0 := by
    refine (congrArg (inner ℂ z) hz).trans ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [inner_smul_right]
    rcases lt_or_ge j i with hj | hj
    · rw [horth j hj,mul_zero]
    · rw [hc j hj,hd j hj,sub_self,zero_mul]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp hz0)

/-- Conjugation preserves the residual equations. Independence then
identifies the two triangular coefficient arrays, including all ties. -/
theorem residualConj186 (r s : Fin m → EuclideanSpace ℂ J)
    (hs : LinearIndependent ℂ s) (he : ∀ i j, s i j = conj (r i j))
    (i : Fin m) (c d : Fin m → ℂ)
    (hc : ∀ j, i ≤ j → c j = if i = j then 1 else 0)
    (hr : (∑ j, c j • r j) = gramSchmidt ℂ r i)
    (hd : (∑ j, d j • s j) = gramSchmidt ℂ s i) :
    ∀ j, d j = conj (c j) := by
  have hinner (a b : Fin m) : inner ℂ (s a) (s b) = conj (inner ℂ (r a) (r b)) := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,he,map_sum,map_mul]
  apply Fintype.linearIndependent_iffₛ.mp hs d (fun k => conj (c k))
  rw [hd]
  symm
  refine residualUnique186 s i _ (fun j hj => ?_) ?_
  · simp [hc j hj]
  intro j hj
  have h : inner ℂ (∑ k, c k • r k) (r j) = 0 := by
    rw [hr,gramSchmidt_inv_triangular ℂ r hj]
  exact Eq.trans (by
    simp only [sum_inner,inner_smul_left,hinner,map_sum,map_mul] :
      inner ℂ (∑ k, conj (c k) • s k) (s j) = conj (inner ℂ (∑ k, c k • r k) (r j)))
      (by rw [h,map_zero])

/-- One radius works for every matrix size, every independent
conjugation-compatible family and every prescribed diagonal. The
lattice rounding is used strictly below that diagonal. -/
theorem round186 (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} {J : Type} [Fintype J]
      (r : (K →ₐ[ℚ] ℂ) → Fin m → EuclideanSpace ℂ J),
      (∀ σ, LinearIndependent ℂ (r σ)) →
      (∀ (σ : K →+* ℂ) i j, r (star σ).toRatAlgHom i j = star (r σ.toRatAlgHom i j)) →
      ∀ q : Fin m → ℕ,
      ∃ (R : Matrix (Fin m) (Fin m) (𝓞 K))
        (c : (K →ₐ[ℚ] ℂ) → Fin m → Fin m → ℂ),
      (∀ i j, i < j → R i j = 0) ∧
      (∀ i, R i i = (q i : 𝓞 K)) ∧
      (∀ σ i j, i ≤ j → c σ i j = if i = j then 1 else 0) ∧
      (∀ σ i, (∑ j, c σ i j • r σ j) = gramSchmidt ℂ (r σ) i) ∧
      ∀ σ i j, ‖σ (R i j : K) - (q i : ℂ) * c σ i j‖ ≤ C := by
  obtain ⟨C,hC⟩ := OAI.NumberTheory.Beal.ArchApprox.rounding (K := K)
  have hpos : 0 < max 1 C := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨max 1 C,hpos,?_⟩
  intro m J _ r hi hs q
  choose c hc he using fun σ i => residualCoefficients186 (r σ) i
  have hconj (σ : K →+* ℂ) (i j : Fin m) :
      c (star σ).toRatAlgHom i j = conj (c σ.toRatAlgHom i j) :=
    residualConj186 _ _ (hi (star σ).toRatAlgHom) (hs σ) i _ _
      (hc σ.toRatAlgHom i) (he σ.toRatAlgHom i) (he (star σ).toRatAlgHom i) j
  choose w hw using fun i j => hC
    (fun σ => (q i : ℂ) * c σ.toRatAlgHom i j) (by
      intro σ
      rw [hconj,map_mul,map_natCast])
  let R : Matrix (Fin m) (Fin m) (𝓞 K) :=
    Matrix.of fun i j => if j < i then w i j else if i = j then q i else 0
  refine ⟨R,c,fun i j h => ?_,fun i => ?_,hc,he,fun σ i j => ?_⟩
  · simp [R,h.not_gt,h.ne]
  · simp [R]
  · rcases lt_or_ge j i with h | h
    · rw [show R i j = w i j from ite_eq_left h]
      exact (hw i j σ.toRingHom).trans (le_max_right ..)
    · rw [hc σ i j h]
      rcases h.eq_or_lt with rfl | ht
      · simp [R]
      · simp [R,ht.not_gt,ht.ne]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residualCoefficients186
#print axioms Erdos366.Skeleton.Neutral.residualUnique186
#print axioms Erdos366.Skeleton.Neutral.residualConj186
#print axioms Erdos366.Skeleton.Neutral.round186
