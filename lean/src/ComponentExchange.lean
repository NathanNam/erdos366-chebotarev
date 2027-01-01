import ComponentArch

/-! One positive level of the scalar split and the two symmetric exchanges.
The arbitrary maps are the inclusion and projection in the chosen adapted
basis. At an unrelated flag the priority inequalities suffice. -/
namespace Global366.SlotEnergy.Component
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The subspace in an increase takes its induced level.
The output in the quotient is the image of the same input level. -/
theorem increase_away (A : Submodule K V) (B : Submodule K W) (ι : W →ₗ[K] V)
    (h : B = ⊥ ∨ A = ⊤) :
    (∀ w, ((-ι w) ∈ A ∧ w ∈ B) ↔ w ∈ B) ∧
    (∀ u, (∃ v ∈ A, ∃ w ∈ B, v + ι w = u) ↔ u ∈ A) := by
  have hi (w : W) (hw : w ∈ B) : ι w ∈ A := by
    rcases h with h | h
    · rw [h, Submodule.mem_bot] at hw
      simp [hw]
    · simp [h]
  exact ⟨fun w => ⟨And.right, fun hw => ⟨A.neg_mem (hi w hw),hw⟩⟩,
    fun u => ⟨by
      rintro ⟨v,hv,w,hw,rfl⟩
      exact A.add_mem hv (hi w hw),
      fun hu => ⟨u,hu,0,B.zero_mem,by simp⟩⟩⟩

theorem decrease_away (A : Submodule K V) (B : Submodule K W) (π : V →ₗ[K] W)
    (h : A = ⊥ ∨ B = ⊤) :
    (∀ v, (v ∈ A ∧ π v ∈ B) ↔ v ∈ A) ∧
    (∀ u, (∃ v ∈ A, ∃ w ∈ B, w - π v = u) ↔ u ∈ B) := by
  have hp (v : V) (hv : v ∈ A) : π v ∈ B := by
    rcases h with h | h
    · rw [h, Submodule.mem_bot] at hv
      simp [hv]
    · simp [h]
  exact ⟨fun v => ⟨And.left, fun hv => ⟨hv,hp v hv⟩⟩,
    fun u => ⟨by
      rintro ⟨v,hv,w,hw,rfl⟩
      exact B.sub_mem hw (hp v hv),
      fun hu => ⟨0,A.zero_mem,u,hu,by simp⟩⟩⟩

/-- The level of one scalar row of order a. -/
def line (K : Type) [Field K] (a k : ℕ) : Submodule K K :=
  if k ≤ a then ⊤ else ⊥

theorem line_mem (x : K) (a k : ℕ) :
    x ∈ line K a k ↔ k ≤ a ∨ x = 0 := by
  by_cases h : k ≤ a <;> simp [line,h]

theorem diagonal_level (a b k : ℕ) (x : K) :
    (x ∈ line K a k ∧ x ∈ line K b k) ↔ x ∈ line K (min a b) k := by
  simp only [line_mem, le_min_iff]
  tauto

theorem difference_level (a b k : ℕ) (z : K) :
    (∃ x ∈ line K a k, ∃ y ∈ line K b k, y-x=z) ↔ z ∈ line K (max a b) k := by
  simp only [line_mem, le_max_iff]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    rcases hx with hx | rfl
    · exact Or.inl (Or.inl hx)
    rcases hy with hy | rfl
    · exact Or.inl (Or.inr hy)
    exact Or.inr (sub_self _)
  · rintro ((ha|hb)|rfl)
    · exact ⟨-z,Or.inl ha,0,Or.inr rfl,by simp⟩
    · exact ⟨0,Or.inr rfl,z,Or.inl hb,by simp⟩
    · exact ⟨0,Or.inr rfl,0,Or.inr rfl,by simp⟩

/-- The symmetric order lists are restricted to their own component.
The residual subspace B can have any dimension at this very same level. -/
theorem restricted_join {I J : Type} [Fintype I] [DecidableEq I]
    (i : I) (q : I → J → ℕ) (v : I → J → V) {k : ℕ} (hk : 0 < k)
    (B : Submodule K W) :
    let A : I → Submodule K V := fun j =>
      Submodule.span K {x | ∃ t, k ≤ (if j = i then q j t else 0) ∧ v j t = x}
    ((Submodule.pi Set.univ A).prod B).map (joinLevel K I V W) = (A i).prod B ∧
      ((Submodule.pi Set.univ A).prod B) ⊓ LinearMap.ker (joinLevel K I V W) = ⊥ := by
  intro A
  have h (j : I) (hj : j ≠ i) : A j = ⊥ := by
    have hno : ¬ k ≤ 0 := Nat.not_le.mpr hk
    simp [A,hj,hno]
  exact ⟨join_image h B,join_kernel h B⟩

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.increase_away
#print axioms Global366.SlotEnergy.Component.decrease_away
#print axioms Global366.SlotEnergy.Component.diagonal_level
#print axioms Global366.SlotEnergy.Component.difference_level
#print axioms Global366.SlotEnergy.Component.restricted_join
