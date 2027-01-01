import OAI.NumberTheory.Beal.WindowPrice.Price
import SK170Common
import SK170Sum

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
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

open Global366.GainLink.Packet
variable (pr : Finset Nat.Primes) (l : ℕ)

/-- Any real lower bounds on the meets that hold at each lab give a
bound at the actual warm price. The witnesses may depend on the lab. -/
theorem prefixAtPrice (sys : WindowPrice.System E) (hc : markerClause d a) (hG : 0 < G)
    (saving : Alphabet d → ℝ)
    (h : ∀ W : ScaledModel v.val a.κ₀,
      ∃ (m : ℕ) (_ : NeZero m) (h : modulus pr l ∣ m) (D : JetRange (G := G) d p v m),
        (∀ r : LiveRun d, d.mesh.z r.val.2.2.1 * (G:ℝ)^60 ≤
          Erdos366.Rho.top v.val.resPrime D.N D.prec D.root) ∧
        ∀ c, Asymptotic.const W.U (a.out.mass * saving c) ≤
          prefixOverlap d p v a W m D pr l h c) :
    (sys.W v.val a.κ₀).cost
        (reducedPrior (XZ d a) pr l (jetLoss d * (G:ℝ)^60) ((G:ℝ)^60)) ≤
      (sys.W v.val a.κ₀).cost (beforePrefixes d a) +
        (∑ _α : Fin a.A, ∑ _k : Fin (batch G), ∑ c,
          (a.out.mass * (Module.finrank ℚ E : ℝ) *
            Real.log (modulus pr l) * (G:ℝ)^60 - a.out.mass * saving c)) := by
  apply (sys.W_transfer v.val a.pos).cost_le_of_ub
  intro W
  obtain ⟨m,hm,hd,D,ht,hs⟩ := h W
  apply (priorPrefixUB d p v a W m D pr l hd hc hG ht).weaken
  simp only [map_sum, map_sub]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun i _ => sub_le_sub_left (hs i) _

/-- The capacity-only inequality holds without a lower bound from the
contact calculation. This includes all letters and all prefix lengths. -/
theorem prefixBasePrice (sys : WindowPrice.System E) (hc : markerClause d a) (hG : 0 < G) :
    (sys.W v.val a.κ₀).cost
        (reducedPrior (XZ d a) pr l (jetLoss d * (G:ℝ)^60) ((G:ℝ)^60)) ≤
      (sys.W v.val a.κ₀).cost (beforePrefixes d a) +
        (a.A:ℝ) * (batch G:ℝ) * (Fintype.card (Alphabet d) *
         (a.out.mass * (Module.finrank ℚ E : ℝ) * Real.log (modulus pr l) * (G:ℝ)^60)) := by
  have h := prefixAtPrice d p v a pr l sys hc hG (fun _ => 0) (by
    intro W
    obtain ⟨m,hm,hd,D,_,_,_,ht⟩ := priorRange (G := G) d p v pr l 0
    refine ⟨m,hm,hd,D,ht,fun c => ?_⟩
    rw [mul_zero,map_zero]
    exact overlap_nonneg d p v a W m D pr l hd c)
  simpa only [mul_zero,sub_zero, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_fin,mul_assoc] using h

/-- Only active x coordinates require a quantitative lower bound.
No hypothesis on the saving for the remaining letters is needed. -/
theorem prefixWithCredit (sys : WindowPrice.System E) (hc : markerClause d a) (hG : 0 < G)
    (h : ∀ W : ScaledModel v.val a.κ₀,
      ∃ (m : ℕ) (_ : NeZero m) (h : modulus pr l ∣ m) (D : JetRange (G := G) d p v m),
        (∀ r : LiveRun d, d.mesh.z r.val.2.2.1 * (G:ℝ)^60 ≤
          Erdos366.Rho.top v.val.resPrime D.N D.prec D.root) ∧
        ∀ i : ↥d.positiveMass, Asymptotic.const W.U
          (a.out.mass * (R (counts d.marked i.val) * ((l:ℝ) * Real.log p.val))) ≤
          prefixOverlap d p v a W m D pr l h (.inl (.inl i))) :
    (sys.W v.val a.κ₀).cost
        (reducedPrior (XZ d a) pr l (jetLoss d * (G:ℝ)^60) ((G:ℝ)^60)) ≤
      (sys.W v.val a.κ₀).cost (beforePrefixes d a) +
        (a.A:ℝ) * (batch G:ℝ) *
          (Fintype.card (Alphabet d) *
           (a.out.mass * (Module.finrank ℚ E : ℝ) * Real.log (modulus pr l) * (G:ℝ)^60)
             - a.out.mass * (rTotal d * ((l:ℝ) * Real.log p.val))) := by
  rw [← priorSum d p a l]
  apply prefixAtPrice d p v a pr l sys hc hG (priorCredit d p l)
  intro W
  obtain ⟨m,hm,hd,D,ht,hs⟩ := h W
  refine ⟨m,hm,hd,D,ht,?_⟩
  rintro ((i|j)|c)
  · exact hs i
  · simpa only [priorCredit,Sum.elim_inl,Sum.elim_inr,mul_zero,map_zero] using
      (overlap_nonneg d p v a W m D pr l hd (.inl (.inr j)))
  · simpa only [priorCredit,Sum.elim_inr,mul_zero,map_zero] using
      (overlap_nonneg d p v a W m D pr l hd (.inr c))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prefixAtPrice
#print axioms Erdos366.Skeleton.Neutral.prefixBasePrice
#print axioms Erdos366.Skeleton.Neutral.prefixWithCredit
