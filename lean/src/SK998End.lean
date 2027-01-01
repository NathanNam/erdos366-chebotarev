import SK997End
import SK990End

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
attribute [local instance] Cone.costs
variable {K U : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype U]
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 18500000
set_option maxRecDepth 62000


variable (P : Finset Nat.Primes) (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    (σ : F →+* L.B)

abbrev alphabet998 (L : ScaledModel v κ) (P : Finset Nat.Primes) (j : L.ι) :=
  letters996 P (L.b j.1)

abbrev tagged998 (U : Type) [Fintype U] (j : L.ι) :=
  (A j).prod (Env.pi (fun _ : U => Env.atom I (alphabet998 L P j)))

def letter998 (U : Type) (k : U) (inv : Bool) (j : L.ι)
    (z : X j × (U → alphabet998 L P j)) := label997 P (L.b j.1) F L σ inv (z.2 k)

omit [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] in
theorem lifts998 (k : U) (inv : Bool) :
    lifts982 (L:=L) I (tagged998 I A P U) (letter998 (X:=X) P F σ U k inv)
      (fun j z => L.red j (letter998 (X:=X) P F σ U k inv j z)) := by
  unfold lifts982
  rw [L.eventually_iff]
  refine .of_forall fun m => ?_
  have h := eventually_all.mpr fun z => (L.lab m).eventually_mem_S
    (ring997 P (L.b m) F L σ m inv z)
  filter_upwards [h] with t ht
  refine ⟨?_,fun z => ⟨ht (z.2 k),rfl⟩⟩
  intro p q hp
  exact congrArg (label997 P (L.b m) F L σ inv) (hp.2 k le_rfl)

theorem tapped998 (k : U) (inv : Bool) (windows : Read L.series A) (h : U → ℝ) :
    Read.tap (up (h k)) (fun j z => L.red j (letter998 (X:=X) P F σ U k inv j z)) ≤
      windows.prod (noise986 L.series I (alphabet998 L P) h) :=
  productTap989 L.series I (alphabet998 L P) h windows k
    (fun j v => L.red j (label997 P (L.b j.1) F L σ inv v))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.alphabet998
#print axioms Erdos366.Skeleton.Neutral.tagged998
#print axioms Erdos366.Skeleton.Neutral.letter998
#print axioms Erdos366.Skeleton.Neutral.lifts998
#print axioms Erdos366.Skeleton.Neutral.tapped998
