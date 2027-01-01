import SK1022End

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
open ProbeCalculus.Internal.Ctx
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X T : ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {A : ∀ j, Env (X j)} {Γ : ProbeCalculus.Internal.Ctx C T} {p : ∀ j, T j → X j}
set_option maxHeartbeats 10200000
set_option maxRecDepth 47000

omit [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] in
theorem available1029 {r t : ℝ} (ht : Γ.At (fun _ => up r) p) :
    (Γ.shift (fun _ => up t)).At (fun _ => up (r+t)) p := by
  rw [at_shift]
  convert ht using 1
  funext j
  simp only [Pi.sub_apply,up_add,add_sub_cancel_right]

omit [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] in
theorem assign1029 {r t : ℝ} (hx : Γ.Local A p)
    (ht : Γ.At (fun _ => up r) p) (hl : 0 ≤ r+t) :
    (Γ.shift (fun _ => up t)).Assigns A p := by
  refine ⟨hx,(available1029 (t:=t) ht).cool ?_⟩
  exact .of_forall fun _ _ => by simpa using hl

omit [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] in
theorem separate1029 {J : Type} [Finite J] {Y : ι → Type}
    (f : J → ∀ j, X j → Y j) (a : J → ℝ) (r : ℝ)
    (ha : ∀ k, r ≤ a k)
    (ht : ∀ k, Γ.At (fun _ => up (a k)) (fun j z => f k j (p j z)))
    (hs : ∀ᶠ j in u, ∀ z z', (∀ k, f k j (p j z) = f k j (p j z')) → p j z = p j z') :
    Γ.At (fun _ => up r) p := by
  have all : Γ.At (fun _ => up r) (fun j z k => f k j (p j z)) := by
    refine at_pi.mpr fun k => (ht k).cool ?_
    exact .of_forall fun _ _ => by simpa using ha k
  exact all.of_factors (hs.mono fun _ h _ _ e => h _ _ (congrFun e))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.available1029
#print axioms Erdos366.Skeleton.Neutral.assign1029
#print axioms Erdos366.Skeleton.Neutral.separate1029
