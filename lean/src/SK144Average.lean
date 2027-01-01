import SK144Lab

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

variable (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G)
  (p : Nat.Primes) (v : PPlace E p.val)

/-- Only one positive extension at this place. It is fixed before
the tail of G, and works simultaneously for all the prefixes. -/
def localTail : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ᶠ G : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
    perLab d b t U p v (q G) l k

theorem average (hp : p ∈ b.pr) (hcal : calibrated d b U sys q)
    (h : localTail d b t U q p v) : exchangeEstimate d b t U sys q p v := by
  obtain ⟨k,hk,ht⟩ := h
  have hres : priorReserve d sys b.pr q := hcal.2.1.2.1
  intro ε hε
  have he : 0 < ε/2 := by positivity
  have big : ∀ᶠ G : ℕ in atTop, 2/ε < (G:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [ht,hres.1 1,hres.2 k hk _ he,big,eventually_gt_atTop 0]
    with G hG hbase htop hεG hg
  have small : tiny 1 G ≤ ε/2 := by
    unfold tiny
    rw [pow_one]
    apply (div_le_iff₀ (by positivity : 0 < (G:ℝ))).mpr
    linarith only [(div_lt_iff₀ hε).mp hεG]
  have hh : prefixMean G (fun l => overlap d b t p v +
      changeOfTop d b p v (q G) l k sys - ε/2) ≤
      prefixMean G (warmShare d b t U (q G) sys p v) := by
    apply prefix_le_of_all
    intro l hl hu
    have hb : |changeOfBase d b p v (q G) l sys| ≤ ε/2 :=
      ((hbase l hl hu).2.2 p hp v).trans small
    refine le_trans ?_ (addBack d b t U p v (q G) l k sys (hG l hl hu))
    rw [sub_eq_add_neg]
    exact add_le_add le_rfl (abs_le.mp hb).1
  rw [prefix_minus,prefix_plus,prefix_const hg,prefix_const hg] at hh
  have hl : -(ε/2) ≤ prefixMean G (fun l => changeOfTop d b p v (q G) l k sys) :=
    (abs_le.mp (htop p hp v)).1
  linarith only [hh,hl]

end
end Erdos366.Skeleton.Neutral
