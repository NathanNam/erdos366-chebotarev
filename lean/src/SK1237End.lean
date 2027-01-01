import SK1236End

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


open Finset ProbeCalculus.Internal.Ctx
attribute [local instance] Cone.costs
set_option maxHeartbeats 8000000
set_option maxRecDepth 41000
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X : ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    {A : Type} [Fintype A] {Y : A → ι → Type}
    (Γ : ProbeCalculus.Internal.Ctx C X)

theorem redundant1237 (g : ∀ k, X k → ∀ j, Y j k)
    (a : A → ℝ) (ha : ∀ j, 0 ≤ a j)
    (b : ∀ k, Body (C.lab k) (X k))
    (h : ∀ k, Γ.b k = b k + ∑ j, Body.tap (C.lab k) (up (a j)) (fun z => g k z j)) :
    Γ.At 0 g := by
  refine (ProbeCalculus.Internal.Ctx.at_pi (X:=Y)).mpr fun j => ?_
  have hf : Γ.At (fun _ => up (a j)) (fun k z => g k z j) := by
    refine at_body (.of_forall fun k => ?_)
    rw [h k]
    exact (hold1093 (b k) a (fun i z => g k z i) j).le
  exact hf.cool (.of_forall fun k r => by simp [ha j])

theorem zero1237 {F : Type} [Fintype F] {Z : F → ι → Type}
    (g : ∀ k, X k → ∀ j, Y j k) (f : ∀ k, X k → ∀ j, Z j k)
    (a : A → ℝ) (r : F → ℝ) (ha : ∀ j, 0 ≤ a j) (hr : ∀ j, 0 ≤ r j)
    (b : ∀ k, Body (C.lab k) (X k))
    (h : ∀ k, Γ.b k = b k + (∑ j, Body.tap (C.lab k) (up (a j)) (fun z => g k z j)) +
      (∑ j, Body.tap (C.lab k) (up (r j)) (fun z => f k z j))) :
    (Γ.more (fun k => Body.tap (C.lab k) 0 (g k) + Body.tap (C.lab k) 0 (f k))).price =
      Γ.price := by
  refine Free.price (free_add.mpr ⟨?_,?_⟩)
  · exact redundant1237 Γ g a ha (fun k => b k +
      ∑ j, Body.tap (C.lab k) (up (r j)) (fun z => f k z j))
      (fun k => (h k).trans (add_right_comm ..))
  exact redundant1237 Γ f r hr (fun k => b k +
    ∑ j, Body.tap (C.lab k) (up (a j)) (fun z => g k z j)) h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.redundant1237
#print axioms Erdos366.Skeleton.Neutral.zero1237
