import SK147End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)

variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G) (l k : ℕ)
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
variable (Z : ScaledModel v.val a.κ₀) (m : ℕ) [NeZero m]

omit [IsGalois ℚ E] in
theorem seesMatrix {X B C : Type} [Finite X] [Nonempty X] {A : Env X}
    [Fintype B] [Fintype C] {W : World Z.series} {u : W.Val (fun _ => X)}
    (f : B → C → WindowPrice.Test E A) :
    W.Sees ((∑ i, ∑ j, f i j).read Z) u ↔
      W.Assigns (fun _ => A) u ∧ ∀ i j, W.Sees ((f i j).read Z) u := by
  simp only [WindowPrice.Test.read_sum, World.sees_finset_sup, Finset.mem_univ, forall_const]
  exact ⟨fun h => ⟨h.1,fun i => (h.2 i).2⟩,fun h => ⟨h.1,fun i => ⟨h.1,h.2 i⟩⟩⟩

/- Use the current part of each actual active coordinate. The old
windows remain on the larger side of the comparison. -/
omit [IsGalois ℚ E] in
theorem fullMarkers :
    (currentOnly d a ((G:ℝ)^300)).read Z ≤ (first d a).markers.read Z := by
  refine Read.le_iff.mpr fun W u hu => ?_
  change W.Sees ((∑ i, ∑ c, project d a (onX d) i c
    (oneWindow d a i (onX d c))).read Z) u at hu
  unfold currentOnly
  erw [seesMatrix d p v a Z] at hu ⊢
  refine ⟨hu.1, fun i j => ?_⟩
  have he := hu.2 i (.inl (.inl j))
  erw [oneWindow,map_add,WindowPrice.Test.read_add,World.sees_sup] at he
  exact he.1

theorem markerBase :
    (WindowPrice.Test.scale 1 (first d a).background + currentOnly d a ((G:ℝ)^300)).read Z ≤
    (base (first d a) b.pr l).read Z := by
  rw [WindowPrice.Test.scale_one,base,WindowPrice.Test.read_add,
    WindowPrice.Test.read_add, WindowPrice.Test.read_add, WindowPrice.Test.read_add]
  exact le_sup_of_le_left (le_sup_of_le_left (sup_le_sup_left (fullMarkers d p v a Z) _))

end
end Erdos366.Skeleton.Neutral
