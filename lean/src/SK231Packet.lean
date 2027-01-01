import SK231One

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
variable (p : Plan d G)

variable {B R : ℝ} {k : ℕ} (hB : 0 < B) (hR : 0 ≤ R)
  (hs : oldBands d p B k) (hh : heights d p B)
  (ht : ∀ l, (p.tag l).mass ≤ 2*p.out.mass)
  (hψ : ∀ l J (G : ℕ), 1/B ≤ Calibration.logSize J →
    let I := expanded d l J 1 one_pos G
    WindowPrice.psi (I.lo/I.hi) ≤ R)
include hB hR hs hh ht hψ

omit [IsGalois ℚ E] in
theorem packet231 (a : Fin p.A) (c : Current d) :
    let j : Current d → Alphabet d := fun x => Sum.inr (Sum.inr x)
    p.κ₀ * (project d p j a c (windows d p a (j c) ((G:ℝ)^300) 1 one_pos (p.old a))).fee ≤
      (B * G) * (batch G:ℝ) * ((2*p.out.mass) * (Real.exp 1 / Real.exp G) *
        (R + (B*(G:ℝ)^100+1))) := by
  intro j
  have hb : ((p.old a).card:ℝ) ≤ B * G :=
    (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.subset_biUnion_of_mem p.old (Finset.mem_univ a)))).trans hs.1
  let u := (2*p.out.mass) * (Real.exp 1 / Real.exp G) * (R + (B*(G:ℝ)^100+1))
  have hm := p.out.mass_pos
  have hu : 0 ≤ u := by unfold u; positivity
  simp only [windows,map_sum,Finset.mul_sum]
  calc
    _ ≤ ∑ _z ∈ p.old a, ∑ _b : Fin (batch G), u := by
      refine Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun b _ => ?_
      have hZ := hs.2 a z hz
      let q := p.pkt a (j c)
      let f := fun w : Assign d p j => q.leaf z.1 b (w (a,c))
      have hf : (context d p j).Typed (p.tag z.1) f :=
        fun _ _ he => q.ht z.1 b (he (a,c))
      have height (w : Assign d p j) (σ : E →ₐ[ℚ] ℂ) :
          ‖σ (f w : E)‖ ≤ Real.exp (B * (G:ℝ)^100) :=
        (hh a (j c) (w (a,c)) b σ).2 z.1
      exact one231 d p z.1 z.2.2 f hf z.2.1 (by positivity) hR height hZ.1
        (ht _) (hψ _ _ _ hZ.2.1) _
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (batch_pos G).le) hu


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.packet231
