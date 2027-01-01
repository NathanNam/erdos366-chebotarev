import SK228Taps
import SK141Model
import OAI.NumberTheory.Beal.WindowPrice.Price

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
variable {C : Type} [Fintype C] (p : Plan d G) (j : C → Alphabet d)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
omit [IsGalois ℚ E]

/-- A packet coordinate is a pair (assignment index, letter). All its
batch entries stay inside one packet and may be dependent. -/
theorem splitCost228 (U : ∀ a c, Test E (p.pkt a (j c)).env) :
    sys.C.cost (∑ a, ∑ c, project d p j a c (U a c)) =
      ∑ a, ∑ c, sys.C.cost (U a c) := by
  have h := sys.C_transfer.cost_pi
    (X := fun i : Fin p.A × C => (p.pkt i.1 (j i.2)).Ω)
    (A := fun i => (p.pkt i.1 (j i.2)).env) (fun i => U i.1 i.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

theorem background228 :
    sys.C.cost (restrictTo d p j).background =
      ∑ a, ∑ c, sys.C.cost (tapped d p a (j c)) :=
  splitCost228 d p j sys (fun a c => tapped d p a (j c))

/-- Scalar prefix taps when m is positive, literal taps when m is zero. -/
def pieceTap228 (m : ℕ) (t : ℝ) (a : Fin p.A) (c : Alphabet d) :
    Test E (p.pkt a c).env :=
  ∑ b, Test.tap ⟨.full p.out, (p.pkt a c).value b, (p.pkt a c).typed b, m⟩ t

theorem projected228 (m : ℕ) (t : ℝ) :
    (∑ a, ∑ c, project d p j a c (pieceTap228 d p m t a (j c))) =
      ∑ a, ∑ b, ∑ c, Test.tap
        ⟨.full p.out, (restrictTo d p j).value a b c, (restrictTo d p j).typed a b c, m⟩ t := by
  apply Finset.sum_congr rfl
  intro a _
  simp only [pieceTap228, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  erw [project, Test.tap, Test.pull_run, Cmd.pull]
  rfl

def pieceMarkers228 (a : Fin p.A) (c : Alphabet d) : Test E (p.pkt a c).env :=
  windows d p a c ((G : ℝ)^300) p.κ₀ p.pos (now d p c) +
    windows d p a c ((G : ℝ)^300) 1 one_pos (p.old a)

def piecePrior228 (a : Fin p.A) (c : Alphabet d) : Test E (p.pkt a c).env :=
  tapped d p a c + pieceMarkers228 d p a c +
    pieceTap228 d p (modulus pr l) ((G : ℝ)^250) a c

def piece228 (t : ℝ) (a : Fin p.A) (c : Alphabet d) : Test E (p.pkt a c).env :=
  piecePrior228 d p pr l a c + pieceTap228 d p 0 t a c

theorem priorAssembly228 :
    (∑ a, ∑ c, project d p j a c (piecePrior228 d p pr l a (j c))) =
      prior228 (restrictTo d p j) pr l := by
  simp only [piecePrior228, map_add, Finset.sum_add_distrib]
  rw [projected228]
  rfl

theorem splitPrior228 :
    sys.C.cost (prior228 (restrictTo d p j) pr l) =
      ∑ a, ∑ c, sys.C.cost (piecePrior228 d p pr l a (j c)) := by
  rw [← priorAssembly228]
  exact splitCost228 d p j sys _

/-- Additivity for the complete uniform-depth observation, still on the
same assignment space as the prior. No hypothesis on the price witness. -/
theorem split228 (t : ℝ) :
    sys.C.cost (prior228 (restrictTo d p j) pr l + raw228 (restrictTo d p j) t) =
      ∑ a, ∑ c, sys.C.cost (piece228 d p pr l t a (j c)) := by
  have h := splitCost228 d p j sys (fun a c => piece228 d p pr l t a (j c))
  simp only [piece228, map_add, Finset.sum_add_distrib] at h
  rw [priorAssembly228, projected228] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.splitCost228
#print axioms Erdos366.Skeleton.Neutral.background228
#print axioms Erdos366.Skeleton.Neutral.pieceTap228
#print axioms Erdos366.Skeleton.Neutral.projected228
#print axioms Erdos366.Skeleton.Neutral.pieceMarkers228
#print axioms Erdos366.Skeleton.Neutral.piecePrior228
#print axioms Erdos366.Skeleton.Neutral.piece228
#print axioms Erdos366.Skeleton.Neutral.priorAssembly228
#print axioms Erdos366.Skeleton.Neutral.splitPrior228
#print axioms Erdos366.Skeleton.Neutral.split228
