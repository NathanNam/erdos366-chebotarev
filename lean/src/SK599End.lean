import SK598End
import SK591End
import SK177Places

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


open WindowPrice Finset
open scoped BigOperators
set_option maxHeartbeats 5600000
set_option maxRecDepth 23000
variable (p : Plan d G)
variable (s : Gal(E/ℚ) → Prop)
  (F : ↥d.positiveMass → L → Fin 2 → Band) (B : Fin 2 → Band)
  (hu : ∀ i (l : ↥(active596 d p i)), fiber596 d p i l.val =
    univ.image (label592 l.val s (F i l.val)))
  (he : ∀ i (l : ↥(active596 d p i)) j, expanded d l.val (F i l.val j) p.κ₀ p.pos G = B j)
  (hs : ∀ (φ : E →+* ℂ) g, s (partner φ g) ↔ ¬ s g)
  {q t m w : ℝ} (hm : 0 < m) (hw : 0 < w)
  (h₀ : (p.κ₀/(B 0).hi,p.κ₀/(B 0).lo) = (q,q+m))
  (h₁ : (p.κ₀/(B 1).hi,p.κ₀/(B 1).lo) = (t,t+w))
  (Y : ℝ) (hy : 1 ≤ Y)
  (hlog : ∀ j : rows597 d p, Y^2 + jointConstant * Y ≤
    (Real.sqrt (1 + rmsCap d p j.1 j.2.1 j.2.2.val ^ 2))^2 + jointConstant *
      ((Fintype.card Gal(E/ℚ) : ℝ) - 1) * Real.sqrt (1 + rmsCap d p j.1 j.2.1 j.2.2.val ^ 2))

theorem total599 (ho : ∀ a, p.old a = ∅) :
    normalizer (Calibration.first d p) * archFee d p =
      ∑ j : rows597 d p, currentCharge d p j.1 j.2.1 j.2.2.val := by
  unfold archFee
  rw [mul_div_cancel₀ _ (norm177 d p).ne']
  simp only [ho,sum_empty,sum_const_zero,zero_add]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => current596 d p a i

include hu he hs hm hw h₀ h₁ hy hlog

theorem local599 (j : rows597 d p) :
    mass598 d p j * batch G * ((Fintype.card Gal(E/ℚ) : ℝ)/2 *
      target286 True q t m w Y) ≤ currentCharge d p j.1 j.2.1 j.2.2.val := by
  let i := j.2.1
  let l := j.2.2
  refine charge591 d p s (label592 l.val s (F i l.val)) hs (fun _ => rfl)
    ?_ ?_ j.1 i l.val (hu i l) hm hw Y hy (hlog j)
  · intro g hg
    simp only [reciprocal,label592,ite_eq_left hg,he i l]
    exact h₀
  · intro g hg
    simp only [reciprocal,label592,ite_eq_right hg,he i l]
    exact h₁

theorem fee599 (ho : ∀ a, p.old a = ∅) :
    (Fintype.card Gal(E/ℚ) : ℝ)/2 *
      (∑ z : batch597 d p, mass598 d p z.1 * target286 True q t m w Y) ≤
      normalizer (Calibration.first d p) * archFee d p := by
  rw [total599 d p ho,Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  refine le_trans (le_of_eq ?_) (local599 d p s F B hu he hs hm hw h₀ h₁ Y hy hlog j)
  change (Fintype.card Gal(E/ℚ) : ℝ)/2 *
    (∑ _ : Fin (batch G), mass598 d p j * target286 True q t m w Y) = _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.total599
#print axioms Erdos366.Skeleton.Neutral.local599
#print axioms Erdos366.Skeleton.Neutral.fee599
