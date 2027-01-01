import SK221Pack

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
open Erdos366.Skeleton.ShortRows Erdos366.DMap
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
/-- A simultaneous basis in the two-dimensional boxes gives exactly
the pair used by the symmetric-power lift, at every embedding. -/
theorem bridge221 {s ρ ε : ℝ} (hs : 0 < s) (hρ : 1 < ρ)
    (hw : ∀ p : Nat.Primes, (∃ m, ShortRows.resonant D s ρ p m) →
      ∀ v : PPlace E p.val, (T p v).w = 0)
    (B : Module.Basis (Fin 2) E (Row E))
    (hB : ∀ i, B i ∈ rowBall183 (boxes221 d T D σ s ρ) (s * (-(2:ℝ)/3+ε))) :
    ∃ U, shortPair199 d T D σ s ρ ε U := by
  refine ⟨pack221 (B 0) (B 1),packBasis221 B,?_,?_⟩
  · intro p v
    have h (i : Fin 2) : (atPlace221 d T D σ s ρ p v).Contains v.val (B i) := by
      rw [← boxes_eq221]
      exact (hB i).1 v.val
    refine ⟨?_,?_,?_⟩
    · intro hf
      have hf' (i : Fin 2) := h i
      simp only [atPlace221,ite_eq_left hf,weighted221] at hf'
      exact packCoords221 v.val _ _ _ _ _ (hf' 0) (hf' 1)
    · intro m hm
      have hp (i : Fin 2) := h i
      rw [pole_eq221 d T D σ hs hρ v (hw p ⟨m,hm⟩ v) hm] at hp
      let g := (frob v.val)⁻¹ * σ
      let A := algebraMap E v.place.Completion
      obtain ⟨R,he,ha,hb,hc,hd⟩ := packCoords221 v.val (lambda199 d σ g)
        ((order221 D m : ℝ) * Real.log p.val) 0 _ _ (hp 0) (hp 1)
      rw [Real.exp_zero] at hb hd
      refine ⟨mapFour199 A R,?_,packPole221 p v (order221 D m) R.a ha,?_,
        packPole221 p v (order221 D m) R.c hc,?_⟩
      · rw [he]
        exact packMap221 A R (lambda199 d σ g)
      · change ‖algebraMap E v.place.Completion R.b‖ ≤ 1
        rw [Place.norm_algebraMap]
        exact hb
      · change ‖algebraMap E v.place.Completion R.d‖ ≤ 1
        rw [Place.norm_algebraMap]
        exact hd
    · intro hz hoff
      have hint (i : Fin 2) : (Box.std : Box E).Contains v.val (B i) := by
        simpa only [atPlace221,ite_eq_right (not_not.mpr hz),dite_eq_right hoff] using h i
      exact ⟨Box.integral_std _ (hint 0) 0,Box.integral_std _ (hint 0) 1,
        Box.integral_std _ (hint 1) 0,Box.integral_std _ (hint 1) 1⟩
  intro τ
  let v := InfinitePlace.mk τ.toRingHom
  exact ⟨(hB 0).2 v 0,(hB 0).2 v 1,(hB 1).2 v 0,(hB 1).2 v 1⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bridge221
