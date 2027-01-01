import C5Ord
import C5Standard

namespace Erdos366.Prices.Cone
open Erdos366.Prices.Body OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K I D A B Z : Type} [Field K] {v : AbsoluteValue K ℝ}

variable [Fintype I] (X J : I → Type) [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (J i)]

def baseCost (z : ∀ i, J i → Plane) (u : Plane) : ℝ :=
  ∑ i, circleWidth (insert u (Finset.univ.image (z i))) * Real.log (Fintype.card (X i))

theorem standard_raw (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (z : ∀ i, J i → Plane) (u : Plane) :
    raw X J P (finiteCut (Layout.atom u (∀ i, X i))) (standard X) z =
      baseCost X J z u := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  apply WithBot.coe_injective
  rw [raw_spec X J hv P (finite_mass _) (standard_terms X u), finite_price]
  exact standard_price p X J z u

omit [∀ i, Nonempty (J i)] in
theorem compare_raw (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    {C : Cuts A} {E : Cuts B} (hc : C.Mass) (he : E.Mass)
    {S : (∀ i, X i) → A → K} {T : (∀ i, X i) → B → K}
    (hs : Terms C v S) (ht : Terms E v T) :
    ∃ M : A × B → K, M ≠ 0 ∧ ∃ c : ℝ, ↑c = ordinary P (C.prod E) M ∧
      ∀ z, raw X J P E T z ≤ raw X J P C S z + c := by
  obtain ⟨M,hn,_,h⟩ := lemma_3_14 hv hc he hs ht
  obtain ⟨⟨c,hc'⟩,h1,_⟩ := h P
  refine ⟨M,hn,c,hc',fun z => ?_⟩
  rw [← WithBot.coe_le_coe, WithBot.coe_add, raw_spec X J hv P he ht,
    raw_spec X J hv P hc hs, hc']
  exact h1 _ (finite_mass (rearLayout X J z)) (backs X J) (fun _ => finite_decay _ _)

/-- Prices, lines 2176–2185. The bounds are independent even of
the positions, so the same bounds apply to all radii and translations
of the rear configuration. -/
theorem uniform (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    {C : Cuts A} (hc : C.Mass) {S : (∀ i, X i) → A → K} (hs : Terms C v S) :
    ∃ l u : ℝ, ∀ z, l ≤ raw X J P C S z - baseCost X J z 0 ∧
      raw X J P C S z - baseCost X J z 0 ≤ u := by
  obtain ⟨_,_,a,_,ha⟩ := compare_raw X J hv P hc (finite_mass _) hs (standard_terms X 0)
  obtain ⟨_,_,b,_,hb⟩ := compare_raw X J hv P (finite_mass _) hc (standard_terms X 0) hs
  refine ⟨-a,b,fun z => ?_⟩
  rw [← standard_raw X J hv P]
  constructor <;> linarith only [ha z,hb z]

end
end Erdos366.Prices.Cone
