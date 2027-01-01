import SK728End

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
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X}
    {N : ℕ} {P : Mux K A J D N} {v : FinPlace K}
    {L : ScaledModel v 0} {S : P.Schedule v 0} {T : ℝ} (R : S.Run T L)
    (G : ℝ) (E : D → Fin (N+1) → ∀ m : L.I, P.Assign (R.b m) → L.B)
set_option maxHeartbeats 10500000
set_option maxRecDepth 19000

def remainder729 (i : D) (j : Fin (N+1)) (m : L.I) (x : P.Assign (R.b m)) :=
  E i j m x / R.gauge i m / scl728 L (rate728 S T G i j) m

theorem small729 (hG : 0 < G) (i : D) (j : Fin (N+1)) (m : L.I) (x : P.Assign (R.b m))
    (he : (L.lab m).av (E i j m x) ≤
      Real.exp (-((P.score S.h T 0 S.β i (j,none) + G)/L.b m))) :
    (L.lab m).av (remainder729 R G E i j m x) < 1 :=
  strict728 R i j hG m he

variable [Fintype J] [Fintype D]

def lifted729 (i : D) (k : L.ι) (x : R.Data k) : L.B :=
  R.lifted i k x + ∑ j, E i j k.1 x / R.gauge i k.1

theorem scale729 (i : D) (k : L.ι) (x : R.Data k) :
    R.gauge i k.1 * lifted729 R E i k x = R.sensed i k.1 x + ∑ j, E i j k.1 x := by
  rw [lifted729,mul_add,R.scaled,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => mul_div_cancel₀ _ (R.gauge_ne i k.1))

variable [Finite X]

theorem residue729 (hG : 0 < G) (i : D)
    (he : ∀ᶠ m in L.u, ∀ j x, (L.lab m).av (E i j m x) ≤
      Real.exp (-((P.score S.h T 0 S.β i (j,none) + G)/L.b m))) :
    ∀ᶠ k : L.ι in L.U, ∀ x, lifted729 R E i k x ∈ (L.lab k.1).S k.2 ∧
      L.red k (lifted729 R E i k x) = R.mix i k x +
        ∑ j, L.red k (scl728 L (rate728 S T G i j) k.1) *
          L.red k (remainder729 R G E i j k.1 x) := by
  have hb : ∀ᶠ k : L.ι in L.U, ∀ j x,
      remainder729 R G E i j k.1 x ∈ (L.lab k.1).S k.2 := by
    rw [L.eventually_iff]
    filter_upwards [he] with m hm
    exact eventually_all.mpr fun j => eventually_all.mpr fun x =>
      (L.lab m).eventually_mem_S ((L.lab m).mem_O_of_lt (small729 R G E hG i j m x (hm j x)))
  have hp : ∀ᶠ k : L.ι in L.U, ∀ j, scl728 L (rate728 S T G i j) k.1 ∈
      (L.lab k.1).S k.2 := by
    rw [L.eventually_iff]
    exact .of_forall fun m => eventually_all.mpr fun j =>
      (L.lab m).eventually_mem_S (ring728 L (positive728 hG i j R.ok) m)
  filter_upwards [R.lift i,hb,hp] with k hk hm ht x
  let p := fun j => E i j k.1 x / R.gauge i k.1
  have h (j) : p j = scl728 L (rate728 S T G i j) k.1 * remainder729 R G E i j k.1 x :=
    (mul_div_cancel₀ _ (nz728 L _ _)).symm
  have hh (j) : p j ∈ (L.lab k.1).S k.2 := by
    rw [h j]
    exact mul_mem (ht j) (hm j x)
  have hs : (∑ j, p j) ∈ (L.lab k.1).S k.2 := sum_mem fun j _ => hh j
  refine ⟨add_mem (hk x).1 hs,?_⟩
  refine ((L.lab k.1).red_add (hk x).1 hs).trans
    (congrArg₂ (· + ·) (hk x).2 ((sum425 k Finset.univ p hh).trans ?_))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j]
  exact (L.lab k.1).red_mul (ht j) (hm j x)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.remainder729
#print axioms Erdos366.Skeleton.Neutral.small729
#print axioms Erdos366.Skeleton.Neutral.lifted729
#print axioms Erdos366.Skeleton.Neutral.scale729
#print axioms Erdos366.Skeleton.Neutral.residue729
