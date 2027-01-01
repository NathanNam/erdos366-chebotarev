import C5Limit
import R59Realize

namespace Erdos366.ConeBridge
open Erdos366.Prices Erdos366.Prices.Body Erdos366.Prices.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K I X : Type} [Field K] {v : AbsoluteValue K ℝ} [Fintype I] [Fintype X]
    {Z J : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]
    [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    (P : PlanePrice v) (L : Layout Plane X) {S : (∀ i, Z i) → X → K}

omit [∀ i, Nonempty (J i)] in
/-- Keep the body fixed while moving the rear labels in one finite layout.
The body and rear have distinct labels even when their placements coincide. -/
theorem finite_mix (hs : Rear.separated S) (z w : ∀ i, J i → Plane) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    raw Z J (fromLibrary P) (finiteCut L) S (a • z + b • w) ≤
      a * raw Z J (fromLibrary P) (finiteCut L) S z +
      b * raw Z J (fromLibrary P) (finiteCut L) S w := by
  let M : Layout (Plane ⊕ (Σ i, J i)) (X × (∀ i, J i → Z i)) :=
    (L.map Sum.inl).prod
      (Layout.pi fun i => Layout.pi fun j : J i => Layout.atom (.inr ⟨i,j⟩) (Z i))
  let T := single S (backs Z J)
  have ht : Terms (finiteCut L) v S := ⟨fun _ => finite_decay _ _,hs.1,hs.2⟩
  have hn : T ≠ 0 := total_nz ht (backs_nz Z J)
  have eq (u : ∀ i, J i → Plane) :
      raw Z J (fromLibrary P) (finiteCut L) S u =
      amount (fromLibrary P) M T hn (joined id u) := by
    apply WithBot.coe_injective
    rw [raw_spec Z J P.ultra _ (finite_mass _) ht,finite_price,amount_spec]
    have hM : M.map (joined id u) = L.prod (rearLayout Z J u) := by
      simp only [M,Layout.map_prod,Layout.map_pi,Layout.map_atom,← Layout.map_comp]
      change (L.map id).prod (rearLayout Z J u) = _
      rw [Layout.map_id]
    rw [hM]
  have e : joined id (a • z + b • w) = a • joined (id : Plane → Plane) z + b • joined id w := by
    funext x
    cases x with
    | inl p => exact (show a • p + b • p = p by rw [← add_smul,hab,one_smul]).symm
    | inr p => rfl
  rw [eq,eq,eq,e]
  exact (on_layout P.ultra (fromLibrary P) M T hn).1.2
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- The finite-body form of the cone limit, on the original coordinate type. -/
theorem finite_limit (hs : Rear.separated S) (z : ∀ i, J i → Plane) :
    Tendsto (net Z J (fromLibrary P) (finiteCut L) S z) atTop
      (𝓝 (coneValue Z J (fromLibrary P) (finiteCut L) S z)) := by
  let f (t : ℝ) := raw Z J (fromLibrary P) (finiteCut L) S (t • z) - t * baseCost Z J z 0
  have he (t : ℝ) (ht : 0 ≤ t) : f t = net Z J (fromLibrary P) (finiteCut L) S z t := by
    rw [net,base_scale Z J z ht]
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    rintro x - w - a b ha hb hab
    have hm := finite_mix P L hs (x • z) (w • z) ha hb hab
    rw [smul_smul,smul_smul,← add_smul] at hm
    simp only [f,smul_eq_mul]
    linarith only [hm]
  have ht : Terms (finiteCut L) v S := ⟨fun _ => finite_decay _ _,hs.1,hs.2⟩
  obtain ⟨l,u,h⟩ := uniform Z J P.ultra (fromLibrary P) (finite_mass L) ht
  have hl := (ray_limit hconv (l := l) (u := u)
    (fun t hp => by rw [he t hp]; exact h (t • z))).2
  have e : (fun t : ℝ => f (max t 0)) =
      fun t : ℝ => net Z J (fromLibrary P) (finiteCut L) S z (max t 0) :=
    funext fun t => he _ (le_max_right t 0)
  rw [e] at hl
  exact hl.congr' ((eventually_ge_atTop (0:ℝ)).mono he)

end
end Erdos366.ConeBridge
