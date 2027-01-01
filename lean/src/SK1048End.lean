import SK1046End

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


open Finset Real Sensor Profile Asymptotic ScaledModel
attribute [local instance] Cone.costs
set_option maxHeartbeats 850000
set_option maxRecDepth 37000
variable {ι κ : Type} {u : Ultrafilter ι} {v : Ultrafilter κ} {C : ι → Series v}
    {X : ι → κ → Type} [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
    {A : ∀ i j, Env (X i j)} {T : ι × κ → Type}
    [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {Γ : ProbeCalculus.Internal.Ctx (Series.pack u C) T}
    {p : ∀ j, T j → X j.1 j.2}

open ProbeCalculus.Internal.Ctx

omit [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)] in
theorem assignSlices1048 (s : ℝ)
    (hp : (Γ.shift (fun _ => up s)).Assigns (fun z => A z.1 z.2) p) :
    let b := fun z => Body.tap ((Series.pack u C).lab z) (0-up s) (p z)
    Γ.Free b ∧
    ∃ Δ : ∀ i, ProbeCalculus.Internal.Ctx (C i) (fun j => T (i,j)),
      (Γ.more b).Slices Δ ∧
      ∀ᶠ i in u, ((Δ i).shift (fun _ => up s)).Assigns (A i) (fun j => p (i,j)) := by
  intro b
  refine ⟨at_shift.mp hp.2, ?_⟩
  obtain ⟨Δ,hΔ⟩ := (Γ.more b).slices_exists
  refine ⟨Δ,hΔ,?_⟩
  filter_upwards [hΔ,(eventually_tensor ..).mp hp.1] with i hi ha
  refine ⟨ha.mono fun j hj => ?_,at_body (.of_forall fun j => ?_)⟩
  · change ((Δ i).A j).Local (A i j) (p (i,j))
    rw [← (hi j).1]
    exact hj
  · change ((Δ i).b j).shift (up s) + Body.tap _ 0 (p (i,j)) ≤ ((Δ i).b j).shift (up s)
    rw [← (hi j).2,more_b]
    simp [b,add_assoc]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.assignSlices1048
