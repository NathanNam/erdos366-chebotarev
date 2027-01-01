import T18Support

namespace Erdos366.Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

variable [Fintype ι] (D : Data p E ι m)

omit [NumberField E] in
theorem measurable_aligned (B : Set (ℤ × ι)) :
    MeasurableSet {u | aligned D u = B} := by
  have he : {u | aligned D u = B} =
      ⋂ x : ℤ × ι, {u | x ∈ aligned D u ↔ x ∈ B} := by
    ext u
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.ext_iff]
  rw [he]
  apply MeasurableSet.iInter
  intro x
  have hm : MeasurableSet {u | x ∈ aligned D u} :=
    (D.measurable x.2).preimage (measurable_const.mul measurable_id)
  by_cases h : x ∈ B
  · simpa only [h,iff_true] using hm
  · simp only [h,iff_false]
    exact hm.compl

omit [NumberField E] in
theorem finite_selector (a b : ℝ) (ha : 0 < a) :
    ∃ (J : Type) (_ : Fintype J) (_ : MeasurableSpace J) (_ : MeasurableSingletonClass J)
      (pick : ℝ → J) (repr : J → ℝ), Measurable pick ∧
      ∀ u ∈ Set.Ico a b, aligned D u = aligned D (repr (pick u)) := by
  classical
  let v : ℝ → ℝ := fun u => if u ∈ Set.Ico a b then u else a
  have hv : Measurable v := Measurable.ite measurableSet_Ico measurable_id measurable_const
  let S := Set.range (fun u => aligned D (v u))
  obtain ⟨n,hn⟩ := bounded_shifts D a (max a b) ha
  have hS : S.Finite := by
    apply ((Set.finite_Icc (-(n:ℤ)) (n:ℤ)).prod (Set.finite_univ (α:=ι))).powerset.subset
    rintro _ ⟨u,rfl⟩
    refine hn (v u) ?_
    unfold v
    split
    · next h => exact ⟨h.1,h.2.le.trans (le_max_right _ _)⟩
    · exact ⟨le_rfl,le_max_left _ _⟩
  let := hS.fintype
  let : MeasurableSpace S := ⊤
  let : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  let pick : ℝ → S := fun u => ⟨_,u,rfl⟩
  have hm : Measurable pick := by
    apply measurable_to_countable
    intro y
    have he : pick ⁻¹' {pick y} = v ⁻¹' {t | aligned D t = (pick y).val} := by
      ext x
      exact Subtype.ext_iff
    rw [he]
    exact (measurable_aligned D _).preimage hv
  choose rep hrep using fun x : S => (show ∃ u, aligned D (v u) = x.val from x.property)
  refine ⟨S,inferInstance,inferInstance,inferInstance,pick,v ∘ rep,hm,?_⟩
  intro u hu
  rw [Function.comp_apply,hrep]
  change aligned D u = aligned D (v u)
  rw [show v u = u from ite_eq_left hu]

end
end Erdos366.Transport
