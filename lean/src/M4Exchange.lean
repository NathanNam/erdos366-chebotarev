import M4Data

namespace Erdos366.Prices.Mixing
open Erdos366.Prices.Body Erdos366.Prices.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K A B D : Type} [Field K] {v : AbsoluteValue K ℝ}
variable [Finite A] [Finite B] [Finite D]

theorem cost_fst (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane A) (M : Layout Plane B) (F : A → K) (G : B → K)
    (f : A → D) (b : Plane) :
    cost P (L.prod M) (tmul F G) (fun x => f x.1) b =
      cost P L F f b + P.val M G := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  unfold cost
  refine Eq.trans ?_ (p.val_tmul (loc L b D) M (record F f) G)
  let e : (A × B) × D ≃ (A × D) × B :=
    ⟨fun x => ((x.1.1,x.2),x.1.2),fun x => ((x.1.1,x.2),x.1.2),fun _ => rfl,fun _ => rfl⟩
  refine p.val_equiv e ?_ ?_
  · exact fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩
  · intro x
    simp [tmul_apply, record, e, ite_mul]

theorem cost_comm (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane A) (M : Layout Plane B) (F : A → K) (G : B → K)
    (h : A × B → D) (b : Plane) :
    cost P (L.prod M) (tmul F G) h b =
      cost P (M.prod L) (tmul G F) (fun x => h (x.2,x.1)) b := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  unfold cost
  refine p.val_equiv (Equiv.prodCongr (Equiv.prodComm ..) (Equiv.refl _)) ?_ ?_
  · exact fun _ _ _ k => ⟨⟨k.1.2,k.1.1⟩,k.2⟩
  · intro x
    simp [tmul_apply, record, mul_comm]

/-- Move the added duplicate leg from the second factor to the outside. -/
theorem cost_reorder (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane A) (M : Layout Plane B) (F : A → K) (G : B → K)
    (g : B → D) (h : A × B → D) (b q : Plane) :
    cost P (L.prod (loc M q D)) (tmul F (record G g)) (fun z => h (z.1,z.2.1)) b =
      cost P (loc (L.prod M) b D) (record (tmul F G) h) (fun z => g z.1.2) q := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  let e : (A × (B × D)) × D ≃ ((A × B) × D) × D :=
    ⟨fun z => (((z.1.1,z.1.2.1),z.2),z.1.2.2), fun z => ((z.1.1.1,z.1.1.2,z.2),z.1.2),
      fun _ => rfl, fun _ => rfl⟩
  unfold cost
  refine p.val_equiv e ?_ ?_
  · exact fun _ _ _ k => ⟨⟨⟨k.1.1,k.1.2.1⟩,k.2⟩,k.1.2.2⟩
  · intro z
    simp only [record, tmul_apply, e, Equiv.coe_fn_mk]
    split_ifs <;> simp

end
end Erdos366.Prices.Mixing
