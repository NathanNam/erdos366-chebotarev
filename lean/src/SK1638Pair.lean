import SK232Iso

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


open WindowPrice
open scoped NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 680000
set_option maxRecDepth 12500
variable (p : Plan d G) {C D Y : Type} [Fintype C] [Fintype D] [Fintype Y]
  (j : Y → Alphabet d) (e : C ⊕ D ≃ Y)
  (pr : Finset Nat.Primes) (l : ℕ) (z : ℝ)
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
local notation "All" => restrictTo d p j
local notation "Left" => restrictTo d p (j ∘ fun c => e (Sum.inl c))
local notation "Right" => restrictTo d p (j ∘ fun b => e (Sum.inr b))

theorem product1638 (A : Test E (Left).env) (B : Test E (Right).env) :
    (A.pull (local232 d p j (fun c => e (Sum.inl c))) +
      B.pull (local232 d p j (fun b => e (Sum.inr b)))).read Z =
      ((A.read Z).prod (B.read Z)).comap (fun _ => isolate232 d p j e) := by
  let T := A.pull (Env.local_fst (B := (Right).env)) + B.pull Env.local_snd
  have eq : T.pull (isolateEnv232 d p j e).local =
      A.pull (local232 d p j (fun c => e (Sum.inl c))) +
      B.pull (local232 d p j (fun b => e (Sum.inr b))) := by
    unfold T
    rw [map_add, pull_twice, pull_twice]
    rfl
  rw [← eq,Test.read_pull]
  unfold T
  rw [Test.read_add,Test.read_pull,Test.read_pull]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.product1638
