import SK147End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)

variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G) (l k : ℕ)
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
variable (Z : ScaledModel v.val a.κ₀) (m : ℕ) [NeZero m]

/-- Each positive coordinate of each maximal marking run. -/
abbrev MarkKey := Gal(E/ℚ) × Fin (d.mesh.N+1) × Fin (d.mesh.N+1) × ↥d.positiveMass

abbrev LiveRun := {z : MarkKey d // markRun d z.1 z.2.1 z.2.2.1 ∧
    0 < counts d.marked z.2.2.2.val z.1 (d.mesh.z z.2.1)}

def everyRun : List (LiveRun d) := Finset.univ.toList

omit [IsGalois ℚ E] in
theorem listed (r : LiveRun d) : r ∈ everyRun d := Finset.mem_toList.mpr (Finset.mem_univ _)

variable (r : LiveRun d)

def jetKey : Current d := .inl (.inl r.val.2.2.2)

def runBand := Set.Icc (d.mesh.z r.val.2.1) (d.mesh.z r.val.2.2.1)

def runOrder := counts d.marked r.val.2.2.2.val r.val.1 (d.mesh.z r.val.2.1)

omit [IsGalois ℚ E] in
theorem runLeft : 0 < d.mesh.z r.val.2.1 :=
  d.mesh.positive.trans_le (d.mesh.increasing.monotoneOn (Nat.zero_le _)
    (Nat.le_of_lt_succ r.val.2.1.isLt) (Nat.zero_le _))

omit [IsGalois ℚ E] in
theorem runRight : d.mesh.z r.val.2.2.1 ≤ d.mesh.z d.mesh.N :=
  d.mesh.increasing.monotoneOn r.property.1.2.1 (le_refl d.mesh.N) r.property.1.2.1

omit [IsGalois ℚ E] in
theorem runBound : runOrder d r ≤ Fintype.card L := by
  have h (i : L) : SlotEnergy.indicator d.marked r.val.2.2.2.val i
        r.val.1 (d.mesh.z r.val.2.1) ≤ 1 := by
    unfold SlotEnergy.indicator
    split <;> simp
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans (by simp)

def jetHeight (G : ℕ) : ℝ := (G:ℝ)^300 / jetLoss d

structure JetRange where
  N : ℕ
  prec : ℕ
  root : ℕ
  many : 1 ≤ N
  padded : Fintype.card L + N - 1 ≤ prec
  above : prec < root
  enough : d.mesh.z d.mesh.N * jetHeight d G ≤ Erdos366.Rho.top v.val.resPrime N prec root
  divides : v.val.resPrime.val ^ prec ∣ m

end
end Erdos366.Skeleton.Neutral
