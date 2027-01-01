import SK231Rapid
import SK231Prior
import SK230End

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



open scoped BigOperators
open WindowPrice
variable {C : Type} [Fintype C] (p : Plan d G) (j : C → Alphabet d)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes)

omit [IsGalois ℚ E] in
/-- The warm clauses use geometry alone for the change of scale.
Only zero-scale estimates enter in addition to geometry. -/
theorem reserve231 (q : ∀ G, Plan d G) (hg : geometry d q)
    (hzero : ∀ m : ℕ, ∀ᶠ G : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
      ∀ a c, |pieceNet228 d (q G) sys pr l 0 a c| ≤ tiny m G)
    (hbase : ∀ k : ℕ, 0 < k → ∀ᶠ G : ℕ in atTop, ∃ w : Fin (q G).A → ℝ,
      let f := discrepancy230 d (q G) (C := Current d)
        (fun x => Sum.inr (Sum.inr x)) pr sys.C w
      ∀ i : ℕ, 1 ≤ i → i ≤ k → |f i| ≤ (G:ℝ)^39 ∧ |f (G^40+i)| ≤ (G:ℝ)^39) :
    priorReserve d sys pr q := by
  let j : Current d → Alphabet d := fun x => Sum.inr (Sum.inr x)
  constructor
  · intro m
    filter_upwards [hzero (m+1),allHeat231 d q hg pr m,eventually_gt_atTop 0,
      eventually_ge_atTop (Fintype.card (Current d))] with G hz ht hG hc
    intro l hl hl'
    refine ⟨prior231 d (q G) (onX d) sys pr l m hG hc (hz l hl hl'),
      prior231 d (q G) j sys pr l m hG hc (hz l hl hl'),?_⟩
    intro b hb v
    exact (temperature230 d (q G) j sys pr v.val l).trans (ht b hb v)
  · refine tail230 d j sys pr q hbase ?_
    filter_upwards [allHeat231 d q hg pr 0,eventually_ge_atTop 1] with G ht hG
    intro b hb v
    refine (ht b hb v).trans ?_
    rw [tiny,pow_zero,div_one]
    exact one_le_pow₀ (by exact_mod_cast hG)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reserve231
