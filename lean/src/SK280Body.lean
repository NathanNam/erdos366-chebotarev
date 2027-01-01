import SK280Scalars
import SK255End
import SK279End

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


open Gauss PowerPrice OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K F X I : Type} [Fintype I] [DecidableEq I] [Field K] [NumberField K] [Field F]
  {i : K →+* F} (U : Gauss.System i) {ι : Fin 2 × I → Type} [∀ j, Fintype (ι j)]
local notation "ν₀" => Var X ι

/-- Each nonzero entry is paid for by its two signal coordinates.
The same auxiliary coordinate appears in every block. -/
theorem twistGuard280 (w : Option ν₀ → ℝ)
    (hs : ∀ i k, 0 < w (some (.inl ⟨i,k⟩)))
    (a : ∀ k, ι (0,k)) (b : ∀ k, ι (1,k)) (c : I → F)
    (hp : ∀ k, 0 ≤ w none + (w (some (.inl ⟨(0,k),a k⟩)) + w (some (.inl ⟨(1,k),b k⟩))))
    (j l : Fin 2 × I) :
    U.cold.av (((1-U.arena.x w none) • (sheet279 (X:=X) a b c).map
      (MvPolynomial.eval₂Hom U.arena.emb (U.arena.x w ∘ some))) j l) ≤ 1 := by
  obtain ⟨j,k⟩ := j
  obtain ⟨l,p⟩ := l
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,sheet279]
  by_cases hkp : k = p
  · subst p
    rw [Matrix.blockDiagonal_apply_eq]
    let v := U.cold.av
    let z := U.arena.x w
    have hm : v (1-z none) ≤ max 1 (v (z none)) := by
      rw [sub_eq_add_neg]
      exact (U.cold.ultra _ _).trans_eq (by rw [map_one,U.cold.av.map_neg])
    let t := v (z (some (.inl ⟨(0,k),a k⟩))) * v (z (some (.inl ⟨(1,k),b k⟩)))
    have ht : 0 ≤ t := mul_nonneg (v.nonneg _) (v.nonneg _)
    have h1 : t ≤ 1 := by
      simp only [t,v,z,U.generic_cold.av_x,← Real.exp_add,← neg_add,
        Real.exp_le_one_iff,neg_nonpos]
      exact (add_pos (hs (0,k) (a k)) (hs (1,k) (b k))).le
    have h2 : v (z none) * t ≤ 1 := by
      simp only [t,v,z,U.generic_cold.av_x,← Real.exp_add,← neg_add,
        Real.exp_le_one_iff,neg_nonpos]
      exact hp k
    have he : v (1-z none) * (v (U.arena.emb (c k)) * t) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht (scalar255 U _))
        (v.nonneg _)).trans ?_
      refine (mul_le_mul_of_nonneg_right hm ht).trans ?_
      rw [max_mul_of_nonneg _ _ ht,one_mul]
      exact max_le h1 h2
    fin_cases j <;> fin_cases l <;> simp [edge279,mul_assoc] <;> exact he
  · rw [Matrix.blockDiagonal_apply_ne _ _ _ hkp,map_zero,mul_zero,map_zero]
    exact zero_le_one

variable [Algebra ℚ F] [Finite X] [Nonempty X]

/-- The full joint wire fits the original sum of power legs when
all sites agree and each pair covers the auxiliary weight. -/
theorem cold280 (R : Rig F X ι) (h : ℝ) (ht : ∀ j, R.top j = h)
    (w : Option ν₀ → ℝ) (hs : ∀ i k, 0 < w (some (.inl ⟨i,k⟩)))
    (hm : ∀ i k, 0 ≤ w (some (.inr (i,k))))
    (a : ∀ k, ι (0,k)) (b : ∀ k, ι (1,k)) (c : I → F) (B : ℕ)
    (hp : ∀ k, 0 ≤ w none + (w (some (.inl ⟨(0,k),a k⟩)) + w (some (.inl ⟨(1,k),b k⟩)))) :
    (deform197 R.trial (wire250 (S:=Fin 2 × I) R B (sheet279 a b c))).mapCoeff
      (U.arena.eval w) ∈ (powerCostBody280 U R w).lower := by
  let : Algebra ℚ U.cold.lab.K := inferInstanceAs (Algebra ℚ U.B)
  exact powerBody255 (L:=U.cold.lab) R (up h) (fun j => congrArg up (ht j))
    (rat255 U) B (sheet279 a b c) U.arena.emb (U.arena.x w)
    (live280 U w hs R) (twistGuard280 U w hs a b c hp) (marker280 U w hm)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.twistGuard280
#print axioms Erdos366.Skeleton.Neutral.cold280
