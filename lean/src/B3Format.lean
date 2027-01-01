import B3End

namespace Erdos366.Prices.Body
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K X Y Z D : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {W : Finset Plane → ℝ} {I : Type}

/-- Supremum characterization. For a bounded array, an upper bound on all
rectangles is equivalent to one on all finite local projections. This
also applies directly to product and power cuts. -/
theorem ordinary_le_iff (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    {C : Cuts X} (hc : C.Mass) {T : X → K} (ht : C.Decay v T) (b : WithBot ℝ) :
    ordinary P C T ≤ b ↔ ∀ (I : Type) [Finite I] (L : Layout Plane I) (f : I → X),
      L.Local C.full f → P.val L (T ∘ f) ≤ b := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  constructor
  · intro h I fi L f hf
    obtain ⟨n,hn⟩ := (C.dominates p L f hf T).exists
    exact hn.trans ((C.slice_le p (C.bounded_of_decay p hc ht) n).trans h)
  · intro h
    exact C.value_le p (Eventually.of_forall (fun n =>
      h _ (C.lay n) (C.inc n) (fun a i j => (C.rel n a i j).mp)))

/-- Geometric data of a fixed format. All finite axes have been bundled
in A. The r countable legs stay separate at their given positions. -/
structure Format where
  A : Type
  finite : Fintype A
  L : Layout Plane A
  r : ℕ
  z : Fin r → Plane

attribute [instance] Format.finite

namespace Format
abbrev Index (F : Format) := F.A × (Fin F.r → ℕ)
def cut (F : Format) : Cuts F.Index := Cuts.axes F.L F.z

theorem mass (F : Format) : F.cut.Mass := Cuts.axes_mass F.L F.z

/-- Different truncation lengths on different infinite legs. -/
def rect (F : Format) (b : Fin F.r → ℕ) :=
  F.L.prod (Layout.pi fun i => Layout.atom (F.z i) (Fin (b i)))

def embed (F : Format) (b : Fin F.r → ℕ) (x : F.A × (∀ i, Fin (b i))) : F.Index :=
  (x.1, fun i => (x.2 i).val)

theorem rect_local (F : Format) (b : Fin F.r → ℕ) :
    (F.rect b).Local F.cut.full (F.embed b) := by
  intro a i j h
  exact ⟨h.1, fun k hk => congrArg Fin.val (h.2 k hk)⟩

theorem rectangles (F : Format) (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    {T : F.Index → K} (ht : F.cut.Decay v T) :
    ordinary P F.cut T = sSup (Set.range (fun b => P.val (F.rect b) (T ∘ F.embed b))) := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  have hu (b : Fin F.r → ℕ) : P.val (F.rect b) (T ∘ F.embed b) ≤ ordinary P F.cut T :=
    (ordinary_le_iff hv P F.mass ht _).mp le_rfl _ _ _ (F.rect_local b)
  have bd : BddAbove (Set.range (fun b => P.val (F.rect b) (T ∘ F.embed b))) :=
    ⟨_, Set.forall_mem_range.mpr hu⟩
  apply le_antisymm
  · exact F.cut.value_le p (Eventually.of_forall (fun n =>
      le_csSup bd (Set.mem_range_self (fun _ => n))))
  · exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hu)

theorem finite_decay (F : Format) (h : F.r = 0) (T : F.Index → K) :
    F.cut.Decay v T := by
  have : IsEmpty (Fin F.r) := by rw [h]; infer_instance
  let : Fintype F.Index := Fintype.ofEquiv F.A
    ⟨fun a => (a, fun _ => 0), Prod.fst, fun _ => rfl, fun _ => Prod.ext rfl (Subsingleton.elim _ _)⟩
  have hz (x : F.Index) : F.cut.size x = 0 := by
    change (∑ i, (x.2 i : ℝ)) = _
    exact Finset.sum_of_isEmpty _
  refine ⟨1,one_pos,∑ i, v (T i),fun x => ?_⟩
  rw [hz, mul_zero, sub_zero]
  exact ((Finset.single_le_sum (f := fun i => v (T i))
    (fun _ _ => apply_nonneg _ _) (Finset.mem_univ x)).trans
    (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)

end Format


end
end Erdos366.Prices.Body
