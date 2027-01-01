import L62Tilt
import L62Coherence

/-! The actual action of the tilt on any p-killed module. The action is
constructed locally, so modules already over the tilt keep their own action. -/

namespace Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable (p : Nat.Primes) {M : Type} [AddCommGroup M] [Module (prism p).A M]

/-- Every compatible tilt action detects finite presentation in both directions. -/
theorem residue_fp_iff [Module (Tilt p) M]
    (ha : ∀ a : (prism p).A, ∀ m : M, reduction p a • m = a • m) :
    Module.FinitePresentation (prism p).A M ↔ Module.FinitePresentation (Tilt p) M := by
  let _ : Algebra (prism p).A (Tilt p) := (reduction p).toAlgebra
  have : IsScalarTower (prism p).A (Tilt p) M := IsScalarTower.of_algebraMap_smul ha
  have : Module.FinitePresentation (prism p).A (Tilt p) := by
    let f := Algebra.linearMap (prism p).A (Tilt p)
    apply Module.finitePresentation_of_surjective f (reduction_surjective p)
    have he : LinearMap.ker f = RingHom.ker (reduction p) := by
      ext a
      rw [LinearMap.mem_ker, RingHom.mem_ker]
      rfl
    rw [he, ker_reduction]
    exact Submodule.fg_span_singleton _
  constructor
  · intro h
    exact ascend (prism p).A
  · intro h
    exact Module.FinitePresentation.trans (prism p).A M (Tilt p)

/-- Equal constant Witt coefficients give identical actions on p-killed modules. -/
theorem residue_smul_eq (hp : ∀ y : M, (p.val : (prism p).A) • y = 0)
    {a b : (prism p).A} (he : reduction p a = reduction p b) (m : M) :
    a • m = b • m := by
  have hd : (p.val : (prism p).A) ∣ a - b := by
    rw [← Ideal.mem_span_singleton, ← ker_reduction, RingHom.mem_ker,
      map_sub, he, sub_self]
  obtain ⟨u,hu⟩ := hd
  rw [← sub_eq_zero, ← sub_smul, hu, mul_smul, hp]

/-- Act by a Teichmüller representative. Additivity follows from reduction,
even though the Teichmüller map itself need not be additive. -/
theorem residue_action (hp : ∀ y : M, (p.val : (prism p).A) • y = 0) :
    ∃ _inst : Module (Tilt p) M,
      (∀ a : (prism p).A, ∀ m : M, reduction p a • m = a • m) ∧
      (Module.FinitePresentation (prism p).A M ↔ Module.FinitePresentation (Tilt p) M) := by
  let _ : Module (Tilt p) M :=
    { smul := fun z m => bracket p z • m
      one_smul := by
        intro m
        change bracket p 1 • m = m
        exact (residue_smul_eq p hp ((reduction_bracket p 1).trans
          (map_one (reduction p)).symm) m).trans (one_smul _ m)
      mul_smul := by
        intro a b m
        change bracket p (a * b) • m = bracket p a • bracket p b • m
        rw [← mul_smul]
        exact residue_smul_eq p hp (by rw [map_mul, reduction_bracket,
          reduction_bracket, reduction_bracket]) m
      smul_zero := fun a => smul_zero (bracket p a)
      smul_add := fun a x y => smul_add (bracket p a) x y
      add_smul := by
        intro a b m
        change bracket p (a + b) • m = bracket p a • m + bracket p b • m
        rw [← add_smul]
        exact residue_smul_eq p hp (by rw [map_add, reduction_bracket,
          reduction_bracket, reduction_bracket]) m
      zero_smul := by
        intro m
        change bracket p 0 • m = 0
        rw [bracket_zero, zero_smul] }
  have ha (a : (prism p).A) (m : M) : reduction p a • m = a • m :=
    residue_smul_eq p hp (reduction_bracket p (reduction p a)) m
  exact ⟨inferInstance, ha, residue_fp_iff p ha⟩

#print axioms residue_fp_iff
#print axioms residue_smul_eq
#print axioms residue_action

end
end Global366.Jet.L62
