import SK657End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset
open scoped BigOperators

variable {U V W Y : Type} [Fintype U] [Finite V] [Nonempty V]
    [Fintype W] [Fintype Y]

omit [Nonempty V] in
theorem flatten667 (g : (W × Y) → (U × V) → ℝ) :
    letI := Fintype.ofFinite (U × V)
    letI := Fintype.ofFinite V
    (𝔼 j, 𝔼 x, g j x) = 𝔼 v, 𝔼 u, 𝔼 w, 𝔼 y, g (w,y) (u,v) := by
  let := Fintype.ofFinite V
  have he : Fintype.ofFinite (U × V) = (inferInstance : Fintype (U × V)) := Subsingleton.elim _ _
  rw [he,expect_comm]
  have hp : (𝔼 x : U × V, 𝔼 j, g j x) = 𝔼 u, 𝔼 v, 𝔼 j, g j (u,v) :=
    expect_product univ univ (fun x => 𝔼 j, g j x)
  rw [hp,expect_comm]
  refine expect_congr rfl fun v _ => expect_congr rfl fun u _ => ?_
  exact expect_product univ univ (fun j => g j (u,v))

theorem average667 (g : (W × Y) → (U × V) → ℝ) {B : ℝ}
    (h : ∀ v, (𝔼 u, 𝔼 w, 𝔼 y, g (w,y) (u,v)) ≤ B) :
    letI := Fintype.ofFinite (U × V)
    (𝔼 j, 𝔼 x, g j x) ≤ B := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (U × V)
  rw [flatten667 g]
  have he := expect_le_expect (s:=univ) (fun v _ => h v)
  simpa only [Fintype.expect_const] using he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flatten667
#print axioms Erdos366.Skeleton.Neutral.average667
