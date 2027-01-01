import Exterior

/-! A rank-one witness detects every priority failure if the maps are
allowed to vary. A particular fixed map can still work in that case. -/
namespace Global366.SlotEnergy.Component.Exterior
open Module Submodule
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {K V W I J : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (v : Basis I K V) (w : Basis J K W) (a : I → ℕ) (b : J → ℕ)

theorem mem_cut (k : ℕ) (i : I) : v i ∈ cut v a k ↔ k ≤ a i :=
  v.self_mem_span_image (s:={j | k ≤ a j})

def one_entry (i : I) (j : J) : W →ₗ[K] V :=
  (w.coord j).smulRight (v i)

theorem at_entry (i : I) (j : J) : one_entry v w i j (w j) = v i := by
  simp [one_entry,Basis.coord_apply]

theorem detects (i : I) (j : J) (hlt : a i < b j) :
    0 < b j ∧ w j ∈ cut w b (b j) ∧ one_entry v w i j (w j) ∉ cut v a (b j) := by
  rw [at_entry,mem_cut,mem_cut]
  exact ⟨lt_of_le_of_lt (Nat.zero_le _) hlt,le_rfl,not_le.mpr hlt⟩

theorem all_maps_iff :
    (∀ (f : W →ₗ[K] V) k, 0 < k → ∀ y ∈ cut w b k, f y ∈ cut v a k) ↔
      ∀ i j, b j ≤ a i := by
  constructor
  · intro hh i j
    by_contra! hi
    obtain ⟨hp,hw,hn⟩ := detects v w a b i j hi
    exact hn (hh (one_entry v w i j) _ hp _ hw)
  · intro h f k _
    exact SymBlock.Other.outside f _ _ (raise_guard v w a b h k)

theorem raise_guard_iff :
    (∀ k, 0 < k → cut w b k = ⊥ ∨ cut v a k = ⊤) ↔ ∀ i j, b j ≤ a i := by
  refine ⟨fun h => (all_maps_iff v w a b).mp ?_,fun h k _ => raise_guard v w a b h k⟩
  exact fun f k hk => SymBlock.Other.outside f _ _ (h k hk)

theorem lower_guard_iff :
    (∀ k, 0 < k → cut v a k = ⊥ ∨ cut w b k = ⊤) ↔ ∀ i j, a i ≤ b j := by
  rw [raise_guard_iff]
  exact ⟨fun h i j => h j i, fun h j i => h i j⟩

theorem kernel_iff :
    (∀ (ι : W →ₗ[K] V) k, 0 < k →
      ∀ y, ((-ι y) ∈ cut v a k ∧ y ∈ cut w b k) ↔ y ∈ cut w b k) ↔
        ∀ i j, b j ≤ a i := by
  constructor
  · intro h
    apply (all_maps_iff v w a b).mp
    intro ι k hk y hy
    exact neg_mem_iff.mp ((h ι k hk y).mpr hy).1
  · intro h ι k _
    exact (increase_away _ _ ι (raise_guard v w a b h k)).1

theorem graph_iff :
    (∀ (π : V →ₗ[K] W) k, 0 < k →
      ∀ x, (x ∈ cut v a k ∧ π x ∈ cut w b k) ↔ x ∈ cut v a k) ↔
        ∀ i j, a i ≤ b j := by
  constructor
  · intro h i j
    apply (all_maps_iff w v b a).mp _ j i
    intro π k hk x hx
    exact ((h π k hk x).mpr hx).2
  · intro h π k _
    exact (decrease_away _ _ π (lower_guard v w a b h k)).1

end
end Global366.SlotEnergy.Component.Exterior
open Global366.SlotEnergy.Component.Exterior
#print axioms detects
#print axioms all_maps_iff
#print axioms raise_guard_iff
#print axioms lower_guard_iff
#print axioms kernel_iff
#print axioms graph_iff
