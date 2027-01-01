import ScanSlack

/-! Combining filtered components at a fixed slot and a fixed positive level.
The first result takes the image after intersection with the flag. The rest
describe the final sum on the selected graded blocks, retaining arbitrary
residual coordinates. No splitting of the original filtration is assumed. -/
namespace Global366.SlotEnergy.Component
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K V S I : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup S] [Module K S]

/-- U is a component's original level, F its flag step and q the map
to the selected block. The kernel of q may contain earlier active rows.
The equality only uses the disjointness of the original packet spaces. -/
theorem component_flag_image {W : I → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (U F : ∀ i, Submodule K (W i)) (q : ∀ i, W i →ₗ[K] V) :
    (Submodule.pi Set.univ U ⊓ Submodule.pi Set.univ F).map
        (LinearMap.piMap q) =
      Submodule.pi Set.univ (fun i => (U i ⊓ F i).map (q i)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Submodule.mem_pi.mpr fun i hi =>
      ⟨x i, ⟨Submodule.mem_pi.mp hx.1 i hi, Submodule.mem_pi.mp hx.2 i hi⟩, rfl⟩
  · intro hy
    have hl : ∀ i, ∃ x : W i, x ∈ U i ⊓ F i ∧ q i x = y i :=
      fun i => Submodule.mem_pi.mp hy i (Set.mem_univ i)
    choose x hx he using hl
    exact ⟨x, ⟨Submodule.mem_pi.mpr fun i _ => (hx i).1,
      Submodule.mem_pi.mpr fun i _ => (hx i).2⟩, funext he⟩

variable [Fintype I]

/-- Sum the symmetric copies while carrying the residual coordinates unchanged. -/
def joinLevel (K I V S : Type) [Field K] [Fintype I]
    [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S] :
    ((I → V) × S) →ₗ[K] V × S where
  toFun x := (∑ i, x.1 i, x.2)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

variable {A : I → Submodule K V} {i : I}

omit [Fintype I] in
theorem outside_zero (h : ∀ j, j ≠ i → A j = ⊥)
    {x : I → V} (hx : x ∈ Submodule.pi Set.univ A)
    (j : I) (hj : j ≠ i) : x j = 0 := by
  have hxj := Submodule.mem_pi.mp hx j (Set.mem_univ j)
  rwa [h j hj, Submodule.mem_bot] at hxj

theorem sum_selected (h : ∀ j, j ≠ i → A j = ⊥)
    {x : I → V} (hx : x ∈ Submodule.pi Set.univ A) :
    ∑ j, x j = x i :=
  Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun j _ hj => outside_zero h hx j hj)

/-- No positive kernel on the selected copies. In particular the join does
not annihilate a new symmetric coordinate in the presence of residual rows. -/
theorem join_kernel (h : ∀ j, j ≠ i → A j = ⊥) (B : Submodule K S) :
    ((Submodule.pi Set.univ A).prod B) ⊓
      LinearMap.ker (joinLevel K I V S) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have he : (∑ j, x.1 j, x.2) = ((0 : V), (0 : S)) := LinearMap.mem_ker.mp hx.2
  rw [sum_selected h hx.1.1] at he
  rw [Submodule.mem_bot]
  apply Prod.ext
  · funext j
    by_cases hj : j = i
    · subst j
      exact congrArg Prod.fst he
    · exact outside_zero h hx.1.1 j hj
  · exact (Prod.mk.inj he).2

/-- The positive level in the target and all residual coordinates survive. -/
theorem join_image (h : ∀ j, j ≠ i → A j = ⊥) (B : Submodule K S) :
    ((Submodule.pi Set.univ A).prod B).map (joinLevel K I V S) = (A i).prod B := by
  classical
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change (∑ j, x.1 j) ∈ A i ∧ x.2 ∈ B
    rw [sum_selected h hx.1]
    exact ⟨Submodule.mem_pi.mp hx.1 i (Set.mem_univ i), hx.2⟩
  · intro hy
    let x : I → V := fun j => if j = i then y.1 else 0
    have hx : x ∈ Submodule.pi Set.univ A := by
      apply Submodule.mem_pi.mpr
      intro j _
      by_cases hj : j = i
      · subst j
        simpa [x] using (show y.1 ∈ A i from hy.1)
      · simp [x,hj]
    refine ⟨(x,y.2), ⟨hx,hy.2⟩, ?_⟩
    change (∑ j, x j, y.2) = y
    rw [sum_selected h hx]
    simp [x]

/-- With Q equal to the squared norm this gives the positive-level isometry.
Any residual cost contributes the same quantity on both sides. -/
theorem join_quadratic (h : ∀ j, j ≠ i → A j = ⊥)
    (Q : V → ℝ) (hQ : Q 0 = 0) (R : S → ℝ)
    {x : I → V} (hx : x ∈ Submodule.pi Set.univ A) (s : S) :
    Q (joinLevel K I V S (x,s)).1 + R (joinLevel K I V S (x,s)).2 =
      (∑ j, Q (x j)) + R s := by
  change Q (∑ j, x j) + R s = _
  rw [sum_selected h hx]
  congr 1
  exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun j _ hj => (congrArg Q (outside_zero h hx j hj)).trans hQ)).symm

end
end Global366.SlotEnergy.Component

#print axioms Global366.SlotEnergy.Component.component_flag_image
#print axioms Global366.SlotEnergy.Component.join_kernel
#print axioms Global366.SlotEnergy.Component.join_image
#print axioms Global366.SlotEnergy.Component.join_quadratic
