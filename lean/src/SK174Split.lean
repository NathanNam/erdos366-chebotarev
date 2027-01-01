import SK172End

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

omit [IsGalois ℚ E] in
private theorem splitColdPriorTest (a : Plan d G) (sys : WindowPrice.System E)
    (X : WindowPrice.Test E (first d a).env) (Z : WindowPrice.Test E (spare d a).env) :
    sys.C.cost (X.pull (takeFirst_local d a) + Z.pull (takeSpare_local d a)) =
      sys.C.cost X + sys.C.cost Z := by
  let T := X.pull (Env.local_fst (B := (spare d a).env)) + Z.pull Env.local_snd
  have ht : T.pull (iso_env d a).symm.local =
      X.pull (takeFirst_local d a) + Z.pull (takeSpare_local d a) := by
    unfold T
    rw [map_add, pull_twice, pull_twice]
    rfl
  rw [← ht]
  exact (sys.C_transfer.cost_iso (iso_env d a).symm T).trans
    (sys.C_transfer.cost_prod X Z)

omit [IsGalois ℚ E] in
private theorem pairPriorCost (a : Plan d G) (sys : WindowPrice.System E)
    (pr : Finset Nat.Primes) (l : ℕ) :
    priorCost (XZ d a) sys pr l =
      priorCost (first d a) sys pr l + priorCost (spare d a) sys pr l := by
  have h : (XZ d a).background + (XZ d a).markers + prefixes (XZ d a) pr l =
      ((first d a).background + (first d a).markers + prefixes (first d a) pr l).pull
        (takeFirst_local d a) +
      ((spare d a).background + (spare d a).markers + prefixes (spare d a) pr l).pull
        (takeSpare_local d a) := by
    simp only [background_split, splitWindows, splitPrefixes, map_add]
    ac_rfl
  unfold priorCost
  rw [h, background_split, splitColdPriorTest, splitColdPriorTest, add_sub_add_comm, add_div]
  rfl

omit [IsGalois ℚ E] in
private theorem pairCapacity (a : Plan d G) (pr : Finset Nat.Primes) (l : ℕ) :
    capacity d a pr id l = capacity d a pr (onX d) l + capacity d a pr (onZ d) l := by
  unfold capacity
  simp only [id_eq]
  rw [show normalizer (restrictTo d a (onX d)) = normalizer (XZ d a) from rfl,
      show normalizer (restrictTo d a (onZ d)) = normalizer (XZ d a) from rfl,
      ← add_div, ← add_mul, ← Finset.sum_add_distrib]
  refine congrArg (fun z : ℝ => z * batch G / normalizer (XZ d a)) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  exact splitLetters d (fun c => capWindows d a a.κ₀ a.pos (now d a c) +
    capWindows d a 1 one_pos (a.old i) +
    a.out.mass * Module.finrank ℚ E * Real.log (modulus pr l) * (G:ℝ)^250)

omit [IsGalois ℚ E] in
/-- The two separate prior errors add at the same prefix. Product independence
is used before adding ground taps or a mixed extension. -/
theorem pairError (a : Plan d G) (sys : WindowPrice.System E)
    (pr : Finset Nat.Primes) (l : ℕ) :
    priorError d a sys pr l id = priorError d a sys pr l (onX d) +
      priorError d a sys pr l (C := Padded d ⊕ Coord n S) (fun z => Sum.inr (Sum.inr z)) := by
  change priorCost (XZ d a) sys pr l - capacity d a pr id l =
    priorCost (first d a) sys pr l - capacity d a pr (onX d) l +
    (priorCost (spare d a) sys pr l - capacity d a pr (onZ d) l)
  rw [pairPriorCost, pairCapacity, add_sub_add_comm]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pairError
