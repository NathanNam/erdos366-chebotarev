import SK982End
import SK975End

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

variable (X₀ : Fin N → D → ∀ j, X j → L.B) (n₀ : D → ∀ j, X j → L.B)
    (M : Fin N → L.I → Matrix D D L.B)

def raw983 (k : Fin (N+1)) : D → ∀ j, X j → L.B :=
  Fin.reverseInduction (motive:=fun _ => D → ∀ j, X j → L.B) n₀
    (fun b y t j s => X₀ b t j s + ∑ i, M b j.1 t i * y i j s) k

theorem lifted983 (x : Fin N → D → ∀ j, X j → L.R j) (n : D → ∀ j, X j → L.R j)
    (hx : ∀ k i, lifts982 I A (X₀ k i) (x k i))
    (hn : ∀ i, lifts982 I A (n₀ i) (n i))
    (hm : ∀ k t i, ∀ᶠ m in L.u, M k m t i ∈ (L.lab m).O) :
    ∀ k i, lifts982 I A (raw983 X₀ n₀ M k i) (chain975 x n M k i) := by
  intro k
  induction k using Fin.reverseInduction with
  | last =>
    rw [raw983,Fin.reverseInduction_last,terminal975]
    exact hn
  | cast k ih =>
    intro t
    rw [raw983,Fin.reverseInduction_castSucc,chain975,Fin.reverseInduction_castSucc]
    refine plus982 I A (hx k t) ?_
    exact sum982 I A univ
      (x:=fun i j s => M k j.1 t i * raw983 X₀ n₀ M k.succ i j s)
      (y:=fun i j s => L.red j (M k j.1 t i) * chain975 x n M k.succ i j s)
      (fun i => scale982 I A (fun m => M k m t i) (hm k t i) (ih i))

omit [Fintype D] in
theorem matrix983 (w : Fin N → D → ℝ) {R : ℝ} (hr : 0 < R) (hw : ∀ k i, R < w k i)
    (hm : ∀ k, ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      exp (-(safe936 (w k) R t i/L.b m))) :
    ∀ k t i, ∀ᶠ m in L.u, M k m t i ∈ (L.lab m).O := by
  intro k t i
  filter_upwards [hm k] with m hs
  apply (L.lab m).mem_O_of_lt
  exact (hs t i).trans_lt (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (div_pos (positive936 _ (hw k) hr t i) (L.b_pos m))))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raw983
#print axioms Erdos366.Skeleton.Neutral.lifted983
#print axioms Erdos366.Skeleton.Neutral.matrix983
