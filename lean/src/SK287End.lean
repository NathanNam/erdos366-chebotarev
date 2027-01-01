import SK287Wire
import SK287Path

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


open Gauss PowerPrice Finset
open scoped BigOperators
variable {K X D J F B : Type} [Field K] [Field F] [Field B] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J D N)
local notation "ν[" b "]" => Var (P.Assign b) P.Term ⊕ D × Fin (N+1)

def chain287 (i : D) (j : P.Term i) : Finset (D × Fin (N+1)) :=
  edgePath287 i j.1

def edgeScores287 (T b : ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (j : Fin (N+1)) : ℝ :=
  P.score 1 T 0 β i (j,none) / b

/-- In the original scores the only difference between a live term and
its noise terms is the change of top. All the common weight is on edges. -/
theorem residual287 (T b : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ)
    (f : D → ℕ → ℝ) (i : D) (j : P.Term i) :
    weight287 (X:=P.Assign b) (chain287 P) (wt (P.score 1 T δ β) b)
      (increment287 (edgeScores287 P T b β)) f (.inl (.inl ⟨i,j⟩)) =
      if j.2.isSome then 0 else -δ i / b := by
  change P.score 1 T δ β i j / b -
    (∑ l ∈ edgePath287 i j.1, increment287 (edgeScores287 P T b β) l) = _
  rw [telescope287]
  simp only [edgeScores287,WindowPrice.Mux.score,Pi.zero_apply,ite_self,sub_zero]
  split <;> ring

variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  [CharZero F] [IsAlgClosed F]
  (e : K →+* F) (a : Arena F B) (p : PriceAt B) (ha : a.Generic p)

include ha in
/-- The actual price of the cumulative-variable polynomial is the
charge of the original rig with explicit admissible signal variables. -/
theorem realization287 (T b : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ)
    (f : D → ℕ → ℝ) (hf : ∀ i, f i 0 = 0) :
    let R := P.rig e 1 T true b
    let w := wt (P.score 1 T δ β) b
    let u := increment287 (edgeScores287 P T b β)
    let Z := vars287 (X:=P.Assign b) (chain287 P) a w u
    (∀ i j, p.av (Z i j) = Real.exp (-w i j)) ∧
    (lifted287 R (chain287 P)).price a p (weight287 (chain287 P) w u f) =
      R.charge p a.emb Z f := by
  intro R w u Z
  exact ⟨modulus287 (X:=P.Assign b) (chain287 P) ha w u,
    charge287 R (chain287 P) ha w u hf⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chain287
#print axioms Erdos366.Skeleton.Neutral.edgeScores287
#print axioms Erdos366.Skeleton.Neutral.residual287
#print axioms Erdos366.Skeleton.Neutral.realization287
