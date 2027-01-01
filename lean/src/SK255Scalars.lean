import SK255Block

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
variable {K F X : Type} [Field K] [NumberField K] [Field F] {i : K →+* F}
  (U : Gauss.System i) {ι : Fin 2 → Type} [∀ j, Fintype (ι j)]
local notation "ν₀" => Var X ι

theorem scalar255 (c : F) : U.cold.av (U.arena.emb c) ≤ 1 := by
  rw [U.cold_emb]
  by_cases hc : c = 0
  · simp [hc]
  · exact (trivAV_eq_one hc).le

theorem rat255 [Algebra ℚ F] (q : ℚ) :
    U.cold.av (algebraMap ℚ U.B q) ≤ 1 := by
  rw [← RingHom.map_rat_algebraMap U.arena.emb]
  exact scalar255 U _

theorem marker255 (w : Option ν₀ → ℝ)
    (hm : ∀ i k, 0 ≤ w (some (.inr (i,k)))) (j : Fin 2) (k : Fin (Nat.card X)) :
    U.cold.av (PowerPrice.mark (U.arena.x w ∘ some) j k) ≤ 1 := by
  unfold PowerPrice.mark
  split
  · exact (map_one U.cold.av).le
  · rw [Function.comp_apply,U.generic_cold.av_x,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (hm _ _)

theorem live255 (w : Option ν₀ → ℝ)
    (hs : ∀ i k, 0 < w (some (.inl ⟨i,k⟩))) (R : Rig F X ι)
    (j : Fin 2) (x : X) :
    U.cold.av (R.signal U.arena.emb (sig (U.arena.x w ∘ some)) j x) ≤ 1 := by
  refine (R.av_signal_lt U.cold _ _ _ zero_lt_one ?_ x).le
  intro k
  rw [sig,Function.comp_apply,U.generic_cold.av_x,Real.exp_lt_one_iff]
  exact neg_neg_of_pos (hs _ _)

theorem twistGuard255 (w : Option ν₀ → ℝ)
    (hs : ∀ i k, 0 < w (some (.inl ⟨i,k⟩))) (a : ι 0) (b : ι 1) (c : F)
    (h : 0 ≤ w none + (w (some (.inl ⟨0,a⟩)) + w (some (.inl ⟨1,b⟩))))
    (j k : Fin 2) :
    U.cold.av (((1-U.arena.x w none) • (pairPoly252 (X:=X) a b c).map
      (MvPolynomial.eval₂Hom U.arena.emb (U.arena.x w ∘ some))) j k) ≤ 1 := by
  refine block255 a b c _ _ U.cold.av U.cold.ultra (scalar255 U c) ?_ ?_ j k
  · simp only [U.generic_cold.av_x,← Real.exp_add,← neg_add,Real.exp_le_one_iff,neg_nonpos]
    exact (add_pos (hs 0 a) (hs 1 b)).le
  · simp only [U.generic_cold.av_x,← Real.exp_add,← neg_add,Real.exp_le_one_iff,neg_nonpos]
    exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scalar255
#print axioms Erdos366.Skeleton.Neutral.rat255
#print axioms Erdos366.Skeleton.Neutral.marker255
#print axioms Erdos366.Skeleton.Neutral.live255
#print axioms Erdos366.Skeleton.Neutral.twistGuard255
