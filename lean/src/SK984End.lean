import SK982End
import SK976End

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
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} {L : ScaledModel v κ}
    {X : L.ι → Type} (I : Sector) (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000

variable {J : Type} [Fintype J] (f₀ n₀ : D → ∀ j, X j → L.B)
    (e : D → J → L.I → L.B) (y₀ : D → J → ∀ j, X j → L.B)

def rawInput984 (i : D) (j : L.ι) (z : X j) :=
  f₀ i j z + n₀ i j z + ∑ s, e i s j.1 * y₀ i s j z

theorem inputLift984 (f n : D → ∀ j, X j → L.R j)
    (y : D → J → ∀ j, X j → L.R j)
    (hf : ∀ i, lifts982 I A (f₀ i) (f i))
    (hn : ∀ i, lifts982 I A (n₀ i) (n i))
    (hy : ∀ i s, lifts982 I A (y₀ i s) (y i s))
    {d : ℝ} (hd : 0 < d)
    (he : ∀ i, ∀ᶠ m in L.u, ∀ s, (L.lab m).av (e i s m) ≤ exp (-(d/L.b m))) :
    ∀ i, lifts982 I A (rawInput984 f₀ n₀ e y₀ i) (input976 f n e y i) := by
  intro i
  have hm (s : J) : ∀ᶠ m in L.u, e i s m ∈ (L.lab m).O := by
    filter_upwards [he i] with m h
    exact (L.lab m).mem_O_of_lt ((h s).trans_lt (Real.exp_lt_one_iff.mpr
      (neg_neg_of_pos (div_pos hd (L.b_pos m)))))
  exact plus982 I A (plus982 I A (hf i) (hn i))
    (sum982 I A univ (x:=fun s j z => e i s j.1 * y₀ i s j z)
      (y:=fun s j z => L.red j (e i s j.1) * y i s j z)
      (fun s => scale982 I A (e i s) (hm s) (hy i s)))

theorem labels984 {Y : L.I → Type} [∀ m, Finite (Y m)] (E : ∀ m, Env (Y m))
    (v : ∀ m, Y m → L.B)
    (ht : ∀ᶠ m in L.u, (E m).Typed I (v m) ∧ ∀ z, v m z ∈ (L.lab m).O) :
    lifts982 (L:=L) I (fun j => E j.1) (fun j => v j.1)
      (fun j z => L.red j (v j.1 z)) := by
  rw [lifts982,L.eventually_iff]
  filter_upwards [ht] with m hm
  filter_upwards [eventually_all.mpr fun z => (L.lab m).eventually_mem_S (hm.2 z)] with k hk
  exact ⟨hm.1,fun z => ⟨hk z,rfl⟩⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rawInput984
#print axioms Erdos366.Skeleton.Neutral.inputLift984
#print axioms Erdos366.Skeleton.Neutral.labels984
