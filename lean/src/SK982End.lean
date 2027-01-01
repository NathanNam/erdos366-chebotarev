import SK944End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype D]
    {κ : ℝ} {L : ScaledModel v κ}
    {X : L.ι → Type} (I : Sector) (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000

def lifts982 (x : ∀ j, X j → L.B) (y : ∀ j, X j → L.R j) : Prop :=
  ∀ᶠ j in L.U, (A j).Typed I (x j) ∧
    ∀ s, x j s ∈ (L.lab j.1).S j.2 ∧ L.red j (x j s) = y j s

theorem plus982 {x x' : ∀ j, X j → L.B} {y y' : ∀ j, X j → L.R j}
    (h : lifts982 I A x y) (h' : lifts982 I A x' y') :
    lifts982 I A (fun j s => x j s + x' j s) (fun j s => y j s + y' j s) := by
  unfold lifts982 at *
  filter_upwards [h,h'] with j hu hv
  exact ⟨fun _ _ e => congrArg₂ (· + ·) (hu.1 e) (hv.1 e),fun s =>
    ⟨add_mem (hu.2 s).1 (hv.2 s).1, ((L.lab j.1).red_add (hu.2 s).1 (hv.2 s).1).trans
      (congrArg₂ (· + ·) (hu.2 s).2 (hv.2 s).2)⟩⟩

theorem scale982 (u : L.I → L.B) (hu : ∀ᶠ m in L.u, u m ∈ (L.lab m).O)
    {x : ∀ j, X j → L.B} {y : ∀ j, X j → L.R j}
    (h : lifts982 I A x y) :
    lifts982 I A (fun j s => u j.1 * x j s) (fun j s => L.red j (u j.1) * y j s) := by
  have ht : ∀ᶠ j : L.ι in L.U, u j.1 ∈ (L.lab j.1).S j.2 := by
    rw [L.eventually_iff]
    exact hu.mono fun m hm => (L.lab m).eventually_mem_S hm
  unfold lifts982 at *
  filter_upwards [h,ht] with j hj h'
  exact ⟨fun _ _ e => congrArg (u j.1 * ·) (hj.1 e),fun s =>
    ⟨mul_mem h' (hj.2 s).1, ((L.lab j.1).red_mul h' (hj.2 s).1).trans
      (congrArg (L.red j (u j.1) * ·) (hj.2 s).2)⟩⟩

theorem sum982 {J : Type} (s : Finset J)
    {x : J → ∀ j, X j → L.B} {y : J → ∀ j, X j → L.R j}
    (h : ∀ i, lifts982 I A (x i) (y i)) :
    lifts982 I A (fun j z => ∑ i ∈ s, x i j z) (fun j z => ∑ i ∈ s, y i j z) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Eventually.of_forall fun j => ⟨fun _ _ _ => rfl,fun _ => ⟨zero_mem _, (L.lab j.1).red_zero _⟩⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact plus982 I A (h i) ih

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lifts982
#print axioms Erdos366.Skeleton.Neutral.plus982
#print axioms Erdos366.Skeleton.Neutral.scale982
#print axioms Erdos366.Skeleton.Neutral.sum982
