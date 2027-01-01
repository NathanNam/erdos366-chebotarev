import SK971End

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
    {X : L.ι → Type} (c : Cut) (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000

variable (x : Fin N → D → ∀ j, X j → L.R j) (n : D → ∀ j, X j → L.R j)
    (M : Fin N → L.I → Matrix D D L.B)

def chain975 (k : Fin (N+1)) : D → ∀ j, X j → L.R j :=
  Fin.reverseInduction (motive:=fun _ => D → ∀ j, X j → L.R j) n
    (fun b y t j s => x b t j s + ∑ i, L.red j (M b j.1 t i) * y i j s) k

theorem terminal975 : chain975 x n M (Fin.last N) = n := by
  rw [chain975,Fin.reverseInduction_last]

theorem recurse975 (k : Fin N) (j : L.ι) (t : D) (s : X j) :
    chain975 x n M k.castSucc t j s = x k t j s +
      ∑ i, L.red j (M k j.1 t i) * chain975 x n M k.succ i j s := by
  rw [chain975,Fin.reverseInduction_castSucc]
  rfl

theorem typed975 (hx : ∀ k i, ∀ᶠ j in L.U, (A j).Typed c.I (x k i j))
    (hn : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (n i j)) :
    ∀ k i, ∀ᶠ j in L.U, (A j).Typed c.I (chain975 x n M k i j) := by
  intro k
  induction k using Fin.reverseInduction with
  | last => rw [terminal975]; exact hn
  | cast b ih =>
    intro i
    filter_upwards [hx b i,eventually_all.mpr ih] with j hp hq
    intro s t hst
    rw [recurse975,recurse975,hp hst]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => by rw [hq r hst])

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chain975
#print axioms Erdos366.Skeleton.Neutral.terminal975
#print axioms Erdos366.Skeleton.Neutral.recurse975
#print axioms Erdos366.Skeleton.Neutral.typed975
