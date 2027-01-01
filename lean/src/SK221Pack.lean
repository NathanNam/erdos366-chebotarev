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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep

def pack221 {K : Type} (u v : Row K) : Quad K :=
  ⟨u 0, u 1, v 0, v 1⟩

/-- The physical coordinates of a basis have nonzero row determinant. -/
theorem packBasis221 {K : Type} [Field K] (B : Module.Basis (Fin 2) K (Row K)) :
    (pack221 (B 0) (B 1)).det ≠ 0 := by
  have hn := ((Pi.basisFun K (Fin 2)).isUnit_det B).ne_zero
  simpa only [Pi.basisFun_repr, Module.Basis.det_apply, Matrix.det_fin_two,
    Module.Basis.toMatrix_apply, pack221, Quad.det, mul_comm] using hn

omit [IsGalois ℚ E] in
/-- Two memberships in one box are the two rows of the local change
of coordinates, with both column bounds retained. -/
theorem packCoords221 (w : FinPlace E) (Q : Quad E) (a b : ℝ) (u v : Row E)
    (hu : (quadBox221 Q a b).Contains w u)
    (hv : (quadBox221 Q a b).Contains w v) :
    ∃ R : Quad E, pack221 u v = compose199 R Q ∧
      w.abv R.a ≤ Real.exp a ∧ w.abv R.b ≤ Real.exp b ∧
      w.abv R.c ≤ Real.exp a ∧ w.abv R.d ≤ Real.exp b := by
  obtain ⟨c,hc,rfl⟩ := hu
  obtain ⟨f,hf,rfl⟩ := hv
  refine ⟨pack221 c f,?_,hc 0,hc 1,hf 0,hf 1⟩
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  rfl

theorem packMap221 {K F : Type} [Field K] [Field F] (i : K →+* F) (R Q : Quad K) :
    mapFour199 i (compose199 R Q) = compose199 (mapFour199 i R) (mapFour199 i Q) := by
  simp only [compose199, mapFour199, map_add, map_mul]

omit [IsGalois ℚ E] in
theorem packPole221 (p : Nat.Primes) (v : PPlace E p.val) (q : ℕ)
    (a : E) (ha : v.val.abv a ≤ Real.exp (q * Real.log p.val)) :
    ‖(p.val : v.place.Completion)^q * algebraMap E v.place.Completion a‖ ≤ 1 := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [Real.exp_nat_mul,Real.exp_log hp] at ha
  obtain ⟨z,hz,he⟩ := scalarPole183 p v a q ha
  have hn : (p.val : v.place.Completion) ≠ 0 := by
    rw [← map_natCast (algebraMap E v.place.Completion)]
    exact (map_ne_zero _).mpr (by exact_mod_cast p.property.ne_zero)
  rw [← he,mul_div_cancel₀ _ (pow_ne_zero _ hn)]
  exact hz

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pack221
#print axioms Erdos366.Skeleton.Neutral.packBasis221
#print axioms Erdos366.Skeleton.Neutral.packCoords221
#print axioms Erdos366.Skeleton.Neutral.packMap221
#print axioms Erdos366.Skeleton.Neutral.packPole221
