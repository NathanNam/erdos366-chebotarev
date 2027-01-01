import SK305End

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
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open OAI.NumberTheory.Transcendence.Arith.Gauge
open scoped BigOperators
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

/-- Any simultaneous change of the input label leaves a strict
majority overlapping its translate. -/
theorem overlap306 {G : Type} [Group G] [Fintype G] (A : G → Prop) [DecidablePred A]
    (h : 1/2 < 𝔼 u : G, if A u then (1 : ℝ) else 0) (r : G) :
    ∃ u, A u ∧ A (r*u) := by
  by_contra hf
  let f := fun u => if A u then (1 : ℝ) else 0
  have ht : (∑ u, f (r*u)) = ∑ u, f u :=
    Fintype.sum_equiv (Equiv.mulLeft r) _ _ fun _ => rfl
  have he : (∑ u, f u) + ∑ u, f (r*u) ≤ (Fintype.card G : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _u : G, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
        dsimp only [f]
        split <;> split
        · exact False.elim (hf ⟨u,by assumption,by assumption⟩)
        all_goals norm_num
      _ = _ := by simp
  rw [ht] at he
  rw [Fintype.expect_eq_sum_div_card,lt_div_iff₀ (by positivity)] at h
  change (1:ℝ)/2 * Fintype.card G < ∑ u, f u at h
  linarith

/-- A label r gives a well-defined right translation on the orbit. -/
def preserves306 (a : E) (r : Gal(E/ℚ)) : Prop :=
  ∀ s : Gal(E/ℚ), s a = a → s (r a) = r a

omit [IsGalois ℚ E] in
theorem transport306 {a : E} {r : Gal(E/ℚ)} (hr : preserves306 a r)
    {g h : Gal(E/ℚ)} (he : g a = h a) : g (r a) = h (r a) := by
  have ht : (h⁻¹*g) a = a := by
    change h.symm (g a) = _
    rw [he,AlgEquiv.symm_apply_apply]
  have hu : h.symm (g (r a)) = r a := hr _ ht
  exact (h.apply_symm_apply _).symm.trans (congrArg h hu)

omit [IsGalois ℚ E] in
theorem center306 {g φ : Gal(E/ℚ)} (hy : y ≠ 0)
    (h : 1/2 < share305 x y g φ) {r : Gal(E/ℚ)} (hr : preserves306 (x/y) r) :
    g (r (x/y)) = r (g (x/y)) := by
  unfold share305 at h
  obtain ⟨u,h₁,h₂⟩ := overlap306
    (fun v : Gal(E/ℚ) => g x * (v*φ*v⁻¹) y = g y * (v*φ*v⁻¹) x) h r⁻¹
  have eq (s : Gal(E/ℚ)) (hs : g x * s y = g y * s x) : g (x/y) = s (x/y) := by
    rw [map_div₀,map_div₀,div_eq_div_iff (map_ne_zero_iff _ g.injective |>.mpr hy)
      (map_ne_zero_iff _ s.injective |>.mpr hy),hs,mul_comm]
  have e₁ := eq _ h₁
  have e₂ := eq _ h₂
  rw [show r⁻¹*u*φ*(r⁻¹*u)⁻¹ = r⁻¹ * (u*φ*u⁻¹) * r by group] at e₂
  refine (transport306 hr e₁).trans ?_
  rw [e₂]
  exact (r.apply_symm_apply _).symm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.overlap306
#print axioms Erdos366.Skeleton.Neutral.preserves306
#print axioms Erdos366.Skeleton.Neutral.transport306
#print axioms Erdos366.Skeleton.Neutral.center306
