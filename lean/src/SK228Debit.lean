import SK228Unmix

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
open scoped BigOperators
variable (p : Plan d G) {C D : Type} [Fintype C] [Fintype D] (j : C → Alphabet d)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)

/-- The part independent of both matrices and all depth changes. -/
def debit228 : ℝ :=
  sys.C.cost (restrictTo d p j).background / normalizer (restrictTo d p j) +
    capacity d p pr j l

def localCap228 (a : Fin p.A) (c : Alphabet d) : ℝ :=
  capWindows d p p.κ₀ p.pos (now d p c) + capWindows d p 1 one_pos (p.old a) +
    p.out.mass * Module.finrank ℚ E * Real.log (modulus pr l) * (G:ℝ)^250

/-- At fixed output sector and batch size, include the background and
the full marker and prefix capacity exactly once. -/
def bill228 (a : Fin p.A) (c : Alphabet d) (raw : ℝ) : ℝ :=
  (raw - sys.C.cost (tapped d p a c) - localCap228 d p pr l a c * batch G) /
    ((batch G:ℝ) * p.out.mass)

omit [IsGalois ℚ E] in
theorem billTotal228 (u : Fin p.A → C → ℝ) :
    (∑ a, ∑ c, u a c) / normalizer (restrictTo d p j) -
     ((∑ a : Fin p.A, ∑ c : C, sys.C.cost (tapped d p a (j c))) /
       normalizer (restrictTo d p j) + capacity d p pr j l) =
    (∑ a, ∑ c, bill228 d p sys pr l a (j c) (u a c)) / p.A := by
  simp only [bill228,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [div_div,← sub_add_eq_sub_sub]
  unfold capacity localCap228 normalizer
  simp only [restrictTo]
  rw [← add_div,← sub_div,mul_comm _ (p.A:ℝ),← mul_assoc]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.debit228
#print axioms Erdos366.Skeleton.Neutral.localCap228
#print axioms Erdos366.Skeleton.Neutral.bill228
#print axioms Erdos366.Skeleton.Neutral.billTotal228
