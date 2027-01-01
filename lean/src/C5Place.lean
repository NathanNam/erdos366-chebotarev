import C5Motion
import C5Bounds

namespace Erdos366.Prices.Cone
open Erdos366.Prices.Body OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K I D A B Z : Type} [Field K] {v : AbsoluteValue K ℝ}

variable {H : Type} {r : ℕ} [Fintype A]
abbrev Coordinates (A : Type) (r : ℕ) := A × (Fin r → ℕ)

/-- Label the finite and countable legs before placement. -/
def front (L : Layout H A) (k : Fin r → H) (y : H → Plane) : Cuts (Coordinates A r) :=
  Cuts.axes (L.map y) (y ∘ k)

theorem front_mass (L : Layout H A) (k : Fin r → H) (y : H → Plane) :
    (front L k y).Mass := Cuts.axes_mass _ _

theorem reposition {L : Layout H A} {k : Fin r → H} {y : H → Plane}
    {S : D → Coordinates A r → K} (hs : Terms (front L k y) v S) (y' : H → Plane) :
    Terms (front L k y') v S := ⟨hs.regular,hs.nz,hs.sep⟩

def joined {J : I → Type} (y : H → Plane) (z : ∀ i, J i → Plane) :
    H ⊕ (Σ i, J i) → Plane := Sum.elim y (fun p => z p.1 p.2)

variable [Fintype I] (X J : I → Type) [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (J i)]

variable (P : Functional circleWidth v) (L : Layout H A) (k : Fin r → H)
    (S : (∀ i, X i) → Coordinates A r → K)

def moving (w : H ⊕ (Σ i, J i) → Plane) :=
  raw X J P (front L k (w ∘ Sum.inl)) S (fun i j => w (.inr ⟨i,j⟩))

omit [∀ i, Nonempty (J i)] in
theorem moves (hv : IsNonarchimedean v) {y₀ : H → Plane} (hs : Terms (front L k y₀) v S) :
    ConvexOn ℝ Set.univ (moving X J P L k S) ∧
      ∀ w u, moving X J P L k S (fun i => w i + u) = moving X J P L k S w := by
  let W := H ⊕ (Σ i, J i)
  let C (w : W → Plane) := (front L k (w ∘ Sum.inl)).prod
    (finiteCut (rearLayout X J (fun i j => w (.inr ⟨i,j⟩))))
  let T := single S (backs X J)
  have hm (w) : (C w).Mass := (front_mass _ _ _).prod (finite_mass _)
  have hd (w) : (C w).Decay v T := single_decay hv
    (reposition hs (w ∘ Sum.inl)).regular (fun _ => finite_decay _ _)

  have hl (n : ℕ) : ∃ (Y : Type) (_ : Finite Y) (M : Layout W Y) (U : Y → K),
      ∀ w, (C w).slice (P.toPrice hv circleWidth_nonneg circleWidth_singleton) T n =
        P.val (M.map w) U := by
    let B := (A × (Fin r → Fin n)) × (∀ i, J i → X i)
    let M : Layout W B :=
      ((L.map Sum.inl).prod (Layout.pi fun i => Layout.atom (.inl (k i)) (Fin n))).prod
        (Layout.pi fun i => Layout.pi fun j : J i => Layout.atom (.inr ⟨i,j⟩) (X i))
    let U : B → K := fun x => T ((x.1.1,fun i => (x.1.2 i).val),x.2)
    refine ⟨B,inferInstance,M,U,fun w => ?_⟩
    dsimp only [M,B,W]
    simp only [Layout.map_prod,Layout.map_pi,Layout.map_atom,← Layout.map_comp]
    rfl
  have h := ordinary_motion hv P C T (total_nz hs (backs_nz X J)) hm hd hl
  exact ⟨h.1,fun w u => congrArg (WithBot.unbotD 0) (h.2 w u)⟩

omit [∀ i, Nonempty (J i)] in
theorem raw_mix (hv : IsNonarchimedean v) {y₀ : H → Plane} (hs : Terms (front L k y₀) v S)
    (y y' : H → Plane) (z z' : ∀ i, J i → Plane) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    raw X J P (front L k (a • y + b • y')) S (a • z + b • z') ≤
      a * raw X J P (front L k y) S z + b * raw X J P (front L k y') S z' :=
  (moves X J P L k S hv hs).1.2 (Set.mem_univ (joined y z)) (Set.mem_univ (joined y' z'))
    ha hb hab

end
end Erdos366.Prices.Cone
