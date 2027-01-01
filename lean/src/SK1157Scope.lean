import SK1157Bad
import SK142Separation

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


open Real Finset WindowPrice
set_option maxHeartbeats 3800000
set_option maxRecDepth 44000

omit [IsGalois ℚ E] in
theorem exclude1157 (p : Plan d G) (i : ↥d.positiveMass) (l : L) (g : Gal(E/ℚ))
    (s : ℝ) (hs : 0 < s) (ht : 0 < s*(2*widen1157 G))
    (hA : (l,g,narrow1157 d G l s hs) ∈ p.current i)
    (hB : (l,g,narrow1157 d G l (s*(2*widen1157 G)) ht) ∈ p.current i) :
    ¬currentSeparated d p := by
  let t := 2*widen1157 G
  let r := 2*(widen1157 G)^2
  have hx := wider1157 G
  have h₂ : 2 < t := by unfold t; linarith
  have h₁ : 1 < t := by linarith
  have hr : t < r := by unfold t r; nlinarith
  let A := narrow1157 d G l s hs
  let B := narrow1157 d G l (s*t) ht
  have hba : B.hi < A.lo := nominal1157 d G l s hs t h₂ ht
  have hne : A ≠ B := fun he => (B.lt.trans hba).ne (congrArg Band.lo he.symm)
  let D := expanded d l A p.κ₀ p.pos G
  let F := expanded d l B p.κ₀ p.pos G
  have ha : p.κ₀/D.hi = s := congrArg Prod.fst (reciprocal1157 d p l g s hs)
  have hb : p.κ₀/D.lo = s*r := congrArg Prod.snd (reciprocal1157 d p l g s hs)
  have hc : p.κ₀/F.hi = s*t := congrArg Prod.fst (reciprocal1157 d p l g (s*t) ht)
  have hd : p.κ₀/F.lo = s*t*r := congrArg Prod.snd (reciprocal1157 d p l g (s*t) ht)
  intro hsep
  rcases hsep i l g A B hA hB hne with h | h
  · have hp : p.κ₀/D.hi < p.κ₀/F.lo := by
      rw [ha,hd]
      exact (lt_mul_of_one_lt_right hs h₁).trans (lt_mul_of_one_lt_right ht (h₁.trans hr))
    exact hp.not_ge (div_le_div_of_nonneg_left p.pos.le (D.pos.trans D.lt) h)
  · have hp : p.κ₀/F.hi < p.κ₀/D.lo := by rw [hc,hb]; exact mul_lt_mul_of_pos_left hr hs
    exact hp.not_ge (div_le_div_of_nonneg_left p.pos.le (F.pos.trans F.lt) h)

omit [IsGalois ℚ E] in
theorem calibrated1157 (q : ∀ G, Plan d G) (hg : geometry d q) :
    ∀ᶠ G in atTop, ∀ (i : ↥d.positiveMass) (l : L) (g : Gal(E/ℚ))
      (s : ℝ) (hs : 0 < s) (ht : 0 < s*(2*widen1157 G)),
      ¬ ((l,g,narrow1157 d G l s hs) ∈ (q G).current i ∧
        (l,g,narrow1157 d G l (s*(2*widen1157 G)) ht) ∈ (q G).current i) := by
  filter_upwards [separated d q hg] with G hsep
  exact fun i l g s hs ht h => exclude1157 d (q G) i l g s hs ht h.1 h.2 hsep

theorem selectedRoute1157 (q : ∀ G, Plan d G) (hg : geometry d q)
    (p : PairData181) (sys : WindowPrice.System E)
    (h : ∀ᶠ G in atTop, currentSeparated d (q G) → totalCost1157 d p (q G) sys) :
    ∀ᶠ G in atTop, groupedAt175 d (q G) sys := by
  filter_upwards [separated d q hg,h] with G hs hh
  exact grouped1157 d p _ sys (hh hs)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exclude1157
#print axioms Erdos366.Skeleton.Neutral.calibrated1157
#print axioms Erdos366.Skeleton.Neutral.selectedRoute1157
