import BlockPeak
import BlockOther

/-! At an unrelated piece, a comparison of the numerical orders gives
the required priority at every cut, for arbitrary bases at that piece.
The basis vectors need not be adapted to the map of the exchange. -/
namespace Global366.SlotEnergy.Component.Exterior
open Module Submodule Away
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000

variable {K V W I J : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (v : Basis I K V) (w : Basis J K W) (a : I → ℕ) (b : J → ℕ)

def cut (v : Basis I K V) (a : I → ℕ) (k : ℕ) : Submodule K V :=
  span K {x | ∃ i, k ≤ a i ∧ v i = x}

theorem cut_span (k : ℕ) :
    cut v a k = span K (Set.range (atLevel a v k)) := by
  unfold cut
  apply congrArg (span K)
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩
  · rintro ⟨⟨i,hi⟩,rfl⟩
    exact ⟨i,hi,rfl⟩

theorem active_free (k : ℕ) : LinearIndependent K (atLevel a v k) :=
  v.linearIndependent.comp _ Subtype.val_injective

theorem cut_top (k : ℕ) (h : ∀ i, k ≤ a i) : cut v a k = ⊤ := by
  apply top_unique
  rw [← v.span_eq]
  apply span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i,h i,rfl⟩

theorem cut_bot (k : ℕ) (h : ∀ i, ¬ k ≤ a i) : cut v a k = ⊥ := by
  simp [cut,h]

theorem raise_guard (h : ∀ i j, b j ≤ a i) (k : ℕ) :
    cut w b k = ⊥ ∨ cut v a k = ⊤ := by
  by_cases hx : ∃ j, k ≤ b j
  · obtain ⟨j,hj⟩ := hx
    exact Or.inr (cut_top v a k fun i => hj.trans (h i j))
  · exact Or.inl (cut_bot w b k (not_exists.mp hx))

theorem lower_guard (h : ∀ i j, a i ≤ b j) (k : ℕ) :
    cut v a k = ⊥ ∨ cut w b k = ⊤ :=
  raise_guard w v b a (fun j i => h i j) k

variable [Fintype I] [Fintype J]

structure Increase (v : Basis I K V) (w : Basis J K W) (a : I → ℕ) (b : J → ℕ)
    (ι : W →ₗ[K] V) (k : ℕ) : Prop where
  guard : cut w b k = ⊥ ∨ cut v a k = ⊤
  kernel : ∀ y, ((-ι y) ∈ cut v a k ∧ y ∈ cut w b k) ↔ y ∈ cut w b k
  quotient : ∀ z, (∃ x ∈ cut v a k, ∃ y ∈ cut w b k, x + ι y = z) ↔ z ∈ cut v a k
  volume : ∃ D : RowBasis K (raiseMap ι ∘ pureRows (atLevel a v k) (atLevel b w k))
      (pureRows (atLevel b w k) (atLevel a v k)), D.determinant = 1

structure Decrease (v : Basis I K V) (w : Basis J K W) (a : I → ℕ) (b : J → ℕ)
    (π : V →ₗ[K] W) (k : ℕ) : Prop where
  guard : cut v a k = ⊥ ∨ cut w b k = ⊤
  graph : ∀ x, (x ∈ cut v a k ∧ π x ∈ cut w b k) ↔ x ∈ cut v a k
  quotient : ∀ z, (∃ x ∈ cut v a k, ∃ y ∈ cut w b k, y - π x = z) ↔ z ∈ cut w b k
  volume : ∃ D : RowBasis K (lowerMap π ∘ pureRows (atLevel a v k) (atLevel b w k))
      (pureRows (atLevel a v k) (atLevel b w k)), D.determinant = 1

theorem raise_step (h : ∀ i j, b j ≤ a i) (ι : W →ₗ[K] V) (k : ℕ) :
    Increase v w a b ι k := by
  have hx := raise_guard v w a b h k
  obtain ⟨hker,him⟩ := increase_away _ _ ι hx
  refine ⟨hx,hker,him,?_⟩
  rw [cut_span,cut_span] at hx
  exact increase_original (active_free v a k) (active_free w b k) ι hx

theorem lower_step (h : ∀ i j, a i ≤ b j) (π : V →ₗ[K] W) (k : ℕ) :
    Decrease v w a b π k := by
  have hx := lower_guard v w a b h k
  obtain ⟨hgraph,him⟩ := decrease_away _ _ π hx
  refine ⟨hx,hgraph,him,?_⟩
  rw [cut_span,cut_span] at hx
  exact decrease_volume (active_free v a k) (active_free w b k) π hx

end
end Global366.SlotEnergy.Component.Exterior
open Global366.SlotEnergy.Component.Exterior
#print axioms raise_guard
#print axioms lower_guard
#print axioms raise_step
#print axioms lower_step
