import M4Data

/-! Prices 3.4. Give the two factors separate labels even at coincident
sites. Translation of just one factor and movement of just the tap are
affine families of placements in the joint convexity theorem. -/
namespace Erdos366.Prices.Mixing
open Erdos366.Prices.Body Erdos366.Prices.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {K A B D : Type} [Field K] {v : AbsoluteValue K ℝ}
    [Finite A] [Finite B] [Finite D]

private theorem convex_placement {I E : Type} [AddCommGroup E] [Module ℝ E]
    (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout I A) {F : A → K} (hf : F ≠ 0) (w : E → I → Plane)
    (hw : ∀ (x y : E) (a b : ℝ), a + b = 1 →
      w (a • x + b • y) = a • w x + b • w y) :
    ConvexOn ℝ Set.univ (fun x => (P.val (L.map (w x)) F).unbotD 0) := by
  have he (x : E) : (P.val (L.map (w x)) F).unbotD 0 = amount P L F hf (w x) := by
    rw [← amount_spec P L F hf, WithBot.unbotD_coe]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  dsimp only
  rw [he, he, he, hw x y a b hab]
  exact (on_layout hv P L F hf).1.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Translate the second factor by t • u with the tap fixed at b. -/
theorem shift_convex (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane A) (M : Layout Plane B) {U : A × B → K} (hn : U ≠ 0)
    (h : A × B → D) (b u : Plane) :
    ConvexOn ℝ Set.univ (fun t : ℝ =>
      (cost P (L.prod (M.map (fun x => x + t • u))) U h b).unbotD 0) := by
  let W := Plane ⊕ (Plane ⊕ Unit)
  let Q : Layout W ((A × B) × D) :=
    ((L.map Sum.inl).prod (M.map (Sum.inr ∘ Sum.inl))).prod
      (Layout.atom (.inr (.inr ())) D)
  let w (t : ℝ) : W → Plane :=
    Sum.elim id (Sum.elim (fun x => x + t • u) (fun _ => b))
  have he (t : ℝ) : Q.map (w t) = loc (L.prod (M.map (fun x => x + t • u))) b D := by
    simp only [Q,loc,Layout.map_prod,Layout.map_atom,← Layout.map_comp]
    rw [show w t ∘ Sum.inl = id from rfl, Layout.map_id]
    rfl
  have hw (x y a c : ℝ) (ha : a + c = 1) :
      w (a • x + c • y) = a • w x + c • w y := by
    funext i
    rcases i with z | (z | _)
    · change z = a • z + c • z
      rw [← add_smul, ha, one_smul]
    · change z + (a*x + c*y) • u = a • (z + x • u) + c • (z + y • u)
      rw [smul_add, smul_add, add_add_add_comm (a • z), ← add_smul, ha, one_smul,
        smul_smul, smul_smul, add_smul]
    · change b = a • b + c • b
      rw [← add_smul, ha, one_smul]
  simpa only [he, cost] using convex_placement hv P Q (record_ne hn h) w hw

/-- Move the extra tap while keeping all the prior legs fixed. -/
theorem tap_convex (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane A) {F : A → K} (hf : F ≠ 0) (f : A → D) :
    ConvexOn ℝ Set.univ (fun z => (cost P L F f z).unbotD 0) := by
  let Q : Layout (Plane ⊕ Unit) (A × D) :=
    (L.map Sum.inl).prod (Layout.atom (.inr ()) D)
  let w (z : Plane) : Plane ⊕ Unit → Plane := Sum.elim id (fun _ => z)
  have he (z : Plane) : Q.map (w z) = loc L z D := by
    simp only [Q,loc,Layout.map_prod,Layout.map_atom,← Layout.map_comp]
    rw [show w z ∘ Sum.inl = id from rfl, Layout.map_id]
    rfl
  have hw (x y : Plane) (a b : ℝ) (ha : a + b = 1) :
      w (a • x + b • y) = a • w x + b • w y := by
    funext i
    rcases i with z | _
    · change z = a • z + b • z
      rw [← add_smul, ha, one_smul]
    · rfl
  simpa only [he, cost] using convex_placement hv P Q (record_ne hf f) w hw

#print axioms shift_convex
#print axioms tap_convex
end
end Erdos366.Prices.Mixing
