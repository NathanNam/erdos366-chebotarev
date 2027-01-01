import SK230Bound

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
/-- A coarse polynomial discrepancy at the boundaries already gives
the full quantifier order in the second clause of priorReserve. -/
theorem tail230 (q : ∀ G, Plan d G)
    (hbase : ∀ k : ℕ, 0 < k → ∀ᶠ G : ℕ in atTop, ∃ w : Fin (q G).A → ℝ,
      ∀ i : ℕ, 1 ≤ i → i ≤ k →
        |discrepancy230 d (q G) j pr sys.C w i| ≤ (G:ℝ)^39 ∧
        |discrepancy230 d (q G) j pr sys.C w (G^40+i)| ≤ (G:ℝ)^39)
    (hfee : ∀ᶠ G : ℕ in atTop, ∀ b ∈ pr, ∀ v : PPlace E b.val,
       heat230 d (q G) j v.val ≤ (G:ℝ)^39) :
    ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop,
      ∀ b ∈ pr, ∀ v : PPlace E b.val,
      |prefixMean G (fun l =>
        reserveError (restrictTo d (q G) j) pr (sys.W v.val (q G).κ₀) l k)| ≤ ε := by
  intro k hk ε hε
  filter_upwards [hbase k hk,hfee,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4*k/ε))]
    with G h hb hg hG
  intro b hp v
  obtain ⟨w,hw⟩ := h
  refine (reserve230 d (q G) j sys pr v.val w k _ hw).trans ?_
  apply (div_le_iff₀ (by positivity : 0 < (G:ℝ)^40)).mpr
  calc
    _ ≤ 2*k*((G:ℝ)^39+(G:ℝ)^39) := by gcongr; exact hb b hp v
    _ = (4*k)*(G:ℝ)^39 := by ring
    _ ≤ ((G:ℝ)*ε)*(G:ℝ)^39 :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hG) (by positivity)
    _ = _ := by ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tail230
