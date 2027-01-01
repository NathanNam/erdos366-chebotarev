import SK158End
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

open OAI.NumberTheory.Beal.Cone
attribute [local instance] Erdos366.Columns.library_profiles

omit [IsGalois ℚ E] in
private theorem coldPair (a : Plan d G) (sys : WindowPrice.System E)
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
/-- The complete pre-extension readings and their subtracted backgrounds
both split at the system's cold price. The normalizers agree by definition. -/
theorem observedBase_split (a : Plan d G) (sys : WindowPrice.System E)
    (pr : Finset Nat.Primes) (l : ℕ) :
    observedBase (XZ d a) pr sys.C l =
      observedBase (first d a) pr sys.C l + observedBase (spare d a) pr sys.C l := by
  unfold observedBase
  rw [splitBase, background_split, coldPair, coldPair, add_sub_add_comm, add_div]
  rfl

omit [IsGalois ℚ E] in
private theorem netExtension {C D : Type} [Fintype C] [Fintype D] (r : Readings E C G)
    (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
    (M : Matrix D C (𝓞 E)) (h : D → ℝ) :
    Calibration.net r sys.C (base r pr l + extension r M h) =
      increment r sys pr l M h + observedBase r pr sys.C l := by
  unfold Calibration.net increment observedBase normalizer
  dsimp only
  rw [← add_div, sub_add_sub_cancel]

/-- Exact cold difference at one prefix, before any averaging or forecast bound.
The spare reading contributes precisely the second part of the mixed base. -/
theorem coldChange_eq (a : Plan d G) (sys : WindowPrice.System E)
    (p : Nat.Primes) (v : PPlace E p.val) (l : ℕ) :
    coldChange d b t U a sys p v l =
      increment (XZ d a) sys b.pr l (mixedRows d (localBasis d b p v))
        (localDepth d b t U p v) -
      increment (first d a) sys b.pr l (pureBasis d b.rows)
        (Sum.elim (fun _ => U) (tCoord t)) := by
  unfold coldChange mixedCold mixedTest plain zeroTest zCost
  rw [netExtension, netExtension, observedBase_split]
  abel

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.observedBase_split
#print axioms Erdos366.Skeleton.Neutral.coldChange_eq
