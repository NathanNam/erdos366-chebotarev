import SK146End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone Erdos366.LeafScale
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n) (p : Plan d G)

def onZ (i : Current d) : Alphabet d := .inr (.inr i)

theorem splitLetters {V : Type} [AddCommMonoid V] (f : Alphabet d → V) :
    ∑ j, f j = (∑ j, f (onX d j)) + (∑ j, f (onZ d j)) := by
  simp only [Alphabet, Letters, Tail, Current, Fintype.sum_sum_type]
  rw [← add_assoc]
  rfl

variable {C : Type} [Fintype C] (j : C → Alphabet d)

def oneWindow (i : Fin p.A) (c : Alphabet d) :=
  windows d p i c ((G:ℝ)^300) p.κ₀ p.pos (now d p c) +
    windows d p i c ((G:ℝ)^300) 1 one_pos (p.old i)

def seenWindow (i : Fin p.A) (c : Alphabet d) :=
  project d p id i c (oneWindow d p i c)

theorem pullWindows :
    (restrictTo d p j).markers.pull (selectLocal d p j) =
    ∑ i, ∑ c, seenWindow d p i (j c) := by
  change WindowPrice.Test.pull _ (∑ i, ∑ c, project d p j i c (oneWindow d p i (j c))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact pull_twice (selectLocal d p j) (show
    (context d p j).Local (p.pkt i (j c)).env (fun w => w (i,c)) from
    fun _ _ _ he => he (i,c)) (oneWindow d p i (j c))

theorem splitWindows : (XZ d p).markers =
    (first d p).markers.pull (takeFirst_local d p) +
      (spare d p).markers.pull (takeSpare_local d p) := by
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (pullWindows d p (onX d)).symm (pullWindows d p (onZ d)).symm)
  erw [← Finset.sum_add_distrib]
  exact Finset.sum_congr (rfl : (Finset.univ : Finset (Fin p.A)) = Finset.univ) fun i _ =>
    splitLetters d (seenWindow d p i)

variable (pr : Finset Nat.Primes) (l : ℕ)

def onePrefix (i : Fin p.A) (z : Fin (batch G)) (c : Alphabet d) :
    WindowPrice.Test E (XZ d p).env :=
  WindowPrice.Test.tap ⟨.full p.out, (XZ d p).value i z c, (XZ d p).typed i z c,
    modulus pr l⟩ ((G:ℝ)^250)

theorem pullPrefixes :
    (prefixes (restrictTo d p j) pr l).pull (selectLocal d p j) =
    ∑ i, ∑ z, ∑ c, onePrefix d p pr l i z (j c) := by
  unfold prefixes
  erw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  erw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rfl

theorem splitPrefixes : prefixes (XZ d p) pr l =
    (prefixes (first d p) pr l).pull (takeFirst_local d p) +
      (prefixes (spare d p) pr l).pull (takeSpare_local d p) := by
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (pullPrefixes d p (onX d) pr l).symm (pullPrefixes d p (onZ d) pr l).symm)
  erw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => splitLetters d (onePrefix d p pr l i z)


end
end Erdos366.Skeleton.Neutral
