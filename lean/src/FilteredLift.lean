import ComponentExchange

/-! Lift rows once at their own orders. The same lifts then give a basis
simultaneously at every positive cut. Kernel rows need not be inactive. -/
namespace Global366.SlotEnergy.Component
open Submodule Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {K V W I L : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem lift_step (U : Submodule K V) (q : V →ₗ[K] W) (a : L → V) (b : I → V)
    (ha : LinearIndependent K a) (hA : span K (range a) = U ⊓ LinearMap.ker q)
    (hb : LinearIndependent K (q ∘ b))
    (hB : span K (range (q ∘ b)) = U.map q) (hmem : ∀ i, b i ∈ U) :
    LinearIndependent K (Sum.elim a b) ∧ span K (range (Sum.elim a b)) = U := by
  have hl : span K (range b) ≤ U := by
    refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact hmem i
  have hd : Disjoint (span K (range a)) (span K (range b)) := by
    rw [hA]
    exact (Submodule.range_ker_disjoint hb).symm.mono_left inf_le_right
  refine ⟨ha.sum_type (LinearIndependent.of_comp q hb) hd, ?_⟩
  have hr : range (Sum.elim a b) = range a ∪ range b := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i,rfl⟩
      | inr i => exact Or.inr ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨Sum.inl i,rfl⟩
      · exact ⟨Sum.inr i,rfl⟩
  rw [hr,span_union,hA]
  refine le_antisymm (sup_le inf_le_left hl) ?_
  intro x hx
  have hmap : (span K (range b)).map q = U.map q := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact hB
  have hxq : q x ∈ (span K (range b)).map q := by
    rw [hmap]
    exact ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := hxq
  exact mem_sup.mpr ⟨x-y, ⟨U.sub_mem hx (hl hy),LinearMap.mem_ker.mpr (by
    rw [map_sub,he, sub_self])⟩, y,hy,sub_add_cancel _ _⟩

def atLevel (r : I → ℕ) (v : I → V) (k : ℕ) : {i // k ≤ r i} → V :=
  fun i => v i.val

theorem lift_all_levels (U : ℕ → Submodule K V) (hU : Antitone U)
    (q : V →ₗ[K] W) (a : L → V) (b : I → W) (s : L → ℕ) (r : I → ℕ)
    (hr : ∀ i, 0 < r i)
    (ha : ∀ k, 0 < k → LinearIndependent K (atLevel s a k))
    (hA : ∀ k, 0 < k → span K (range (atLevel s a k)) = U k ⊓ LinearMap.ker q)
    (hb : ∀ k, 0 < k → LinearIndependent K (atLevel r b k))
    (hB : ∀ k, 0 < k → span K (range (atLevel r b k)) = (U k).map q) :
    ∃ v : I → V, (∀ i, v i ∈ U (r i) ∧ q (v i) = b i) ∧
      ∀ k, 0 < k →
        LinearIndependent K (Sum.elim (atLevel s a k) (atLevel r v k)) ∧
        span K (range (Sum.elim (atLevel s a k) (atLevel r v k))) = U k := by
  have h (i : I) : ∃ x ∈ U (r i), q x = b i := by
    change b i ∈ (U (r i)).map q
    rw [← hB (r i) (hr i)]
    exact subset_span ⟨⟨i,le_rfl⟩,rfl⟩
  choose v hv he using h
  refine ⟨v, fun i => ⟨hv i,he i⟩,?_⟩
  intro k hk
  have heq : q ∘ atLevel r v k = atLevel r b k := funext fun i => he i.val
  apply lift_step (U k) q _ _ (ha k hk) (hA k hk)
  · rw [heq]
    exact hb k hk
  · rw [heq]
    exact hB k hk
  · exact fun i => hU i.property (hv i.val)

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.lift_step
#print axioms Global366.SlotEnergy.Component.lift_all_levels
