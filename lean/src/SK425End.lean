import SK289Quote
import OAI.NumberTheory.Beal.Sensor.Account
import OAI.NumberTheory.Beal.Sensor.Lift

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


open WindowPrice Sensor Profile Asymptotic
open OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open OAI.NumberTheory.Beal.ProbeCalculus.World
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : WindowPrice.Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : WindowPrice.Mux.Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

set_option maxHeartbeats 8700000
set_option maxRecDepth 14000

variable (c : ∀ i, Fin N → P.Piece i)
  (u : D → Fin N → ∀ m : L.I, P.Assign (R.b m) → L.B)

theorem sum425 (k : L.ι) {I : Type} (s : Finset I) (p : I → L.B)
    (h : ∀ j, p j ∈ (L.lab k.1).S k.2) :
    L.red k (∑ j ∈ s, p j) = ∑ j ∈ s, L.red k (p j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact (L.lab k.1).red_zero _
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ((L.lab k.1).red_add (h j) (sum_mem fun a _ => h a)).trans (congrArg (_ + ·) ih)

def raised425 (i : D) (j : Fin N) (m : L.I) (x : P.Assign (R.b m)) : L.B :=
  R.phase i (j.succ,some (c i j)) m * L.emb (P.win i).d * u i j m x

theorem reduce425 (i : D) (j : Fin N) (k : L.ι) (x : R.Data k)
    (hp : R.phase i (j.succ,some (c i j)) k.1 ∈ (L.lab k.1).S k.2)
    (hu : u i j k.1 x ∈ (L.lab k.1).S k.2) :
    raised425 R c u i j k.1 x ∈ (L.lab k.1).S k.2 ∧
    L.red k (raised425 R c u i j k.1 x) =
      R.noiseCoeff i j.succ (c i j) k * L.red k (u i j k.1 x) := by
  have hd := L.emb_mem (P.win i).d k.1 k.2
  refine ⟨mul_mem (mul_mem hp hd) hu, ?_⟩
  have hm : L.red k (R.phase i (j.succ,some (c i j)) k.1 * L.emb (P.win i).d) =
      R.noiseCoeff i j.succ (c i j) k := by
    exact ((L.lab k.1).red_mul hp hd).trans (congrArg (_ * ·) (L.red_emb k (P.win i).d))
  exact ((L.lab k.1).red_mul (mul_mem hp hd) hu).trans (congrArg (· * _) hm)

variable [Fintype J] [Fintype D] [Finite X]

def lift425 (i : D) (k : L.ι) (x : R.Data k) : L.B :=
  R.lifted i k x + ∑ j, raised425 R c u i j k.1 x

theorem reduction425 (i : D)
    (hu : ∀ᶠ m in L.u, ∀ j x, (L.lab m).av (u i j m x) < 1) :
    ∀ᶠ k : L.ι in L.U, ∀ x, lift425 R c u i k x ∈ (L.lab k.1).S k.2 ∧
      L.red k (lift425 R c u i k x) = R.mix i k x +
        ∑ j, R.noiseCoeff i j.succ (c i j) k * L.red k (u i j k.1 x) := by
  have hb : ∀ᶠ k : L.ι in L.U, ∀ j x, u i j k.1 x ∈ (L.lab k.1).S k.2 := by
    rw [L.eventually_iff]
    filter_upwards [hu] with m hm
    exact eventually_all.mpr fun j => eventually_all.mpr fun x =>
      (L.lab m).eventually_mem_S ((L.lab m).mem_O_of_lt (hm j x))
  have hp : ∀ᶠ k : L.ι in L.U, ∀ t, R.phase i t k.1 ∈ (L.lab k.1).S k.2 := by
    rw [L.eventually_iff]
    exact .of_forall fun m => eventually_all.mpr fun t =>
      (L.lab m).eventually_mem_S (R.phase_O i t m)
  filter_upwards [R.lift i,hb,hp] with k hk hm ht x
  have hh (j : Fin N) := reduce425 R c u i j k x (ht _) (hm j x)
  have sm : (∑ j, raised425 R c u i j k.1 x) ∈ (L.lab k.1).S k.2 := sum_mem (fun j _ => (hh j).1)
  refine ⟨add_mem (hk x).1 sm, ?_⟩
  exact ((L.lab k.1).red_add (hk x).1 sm).trans
    (congrArg₂ (· + ·) (hk x).2 ((sum425 k Finset.univ
      (fun j => raised425 R c u i j k.1 x) (fun j => (hh j).1)).trans
      (Finset.sum_congr rfl fun j _ => (hh j).2)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sum425
#print axioms Erdos366.Skeleton.Neutral.raised425
#print axioms Erdos366.Skeleton.Neutral.reduce425
#print axioms Erdos366.Skeleton.Neutral.lift425
#print axioms Erdos366.Skeleton.Neutral.reduction425
