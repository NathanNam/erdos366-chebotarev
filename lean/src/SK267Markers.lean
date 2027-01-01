import SK267Base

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
variable (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
omit [IsGalois ℚ E]
set_option maxHeartbeats 9000000
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

/-- Over all labels, the extra cost above the leaf readings is bounded by
the total band length multiplied by the depth increment and the batch size. -/
theorem windows267 [Z.WindowLaws] {t T : ℝ} (ht : t ≤ T)
    (s : ℝ) (hs : 0 < s) (U : Labels E L) :
    ((windows d p a c T s hs U).read Z).UB (leaves267 d p a c Z t)
      (Asymptotic.const Z.U ((batch G:ℝ) * length267 d p s hs U * (T - t))) := by
  have hd : (batch G:ℝ) * length267 d p s hs U * (T - t) =
      ∑ z ∈ U, ∑ _ : Fin (batch G),
        (p.tag z.1).mass * logSize (expanded d z.1 z.2.2 s hs G) * (T - t) := by
    simp only [length267, Finset.mul_sum, Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [hd,map_sum]
  simp only [windows, Test.read_sum]
  refine (Read.ub_finset_sup (S := fun _ => leaves267 d p a c Z t) ?_).mono le_rfl
    (Finset.sup_le fun _ _ => le_rfl)
  intro z _
  rw [map_sum]
  refine (Read.ub_finset_sup (S := fun _ => leaves267 d p a c Z t) ?_).mono le_rfl
    (Finset.sup_le fun _ _ => le_rfl)
  intro b _
  rw [Test.read_win, Win.slope_one rfl]
  let f := RingOfIntegers.mapRingHom z.2.1.toRingHom
  let w : Win E (p.pkt a c).env := Win.marker (p.tag z.1)
    (fun x => f ((p.pkt a c).leaf z.1 b x))
    (fun _ _ h => congrArg f ((p.pkt a c).ht z.1 b h))
  refine (w.read_ub Z (D := expanded d z.1 z.2.2 s hs G) (s := 0) ht).mono le_rfl ?_
  refine (w.read_le_tap Z le_rfl).trans ?_
  refine (post266 Z.series _ t ((p.pkt a c).leaf z.1 b) f).trans ?_
  unfold leaves267
  let tap (l : L) (b : Fin (batch G)) : Read Z.series (fun _ => (p.pkt a c).env) :=
    Read.tap (up t) (fun _ => (p.pkt a c).leaf l b)
  exact (Finset.le_sup (f := tap z.1) (Finset.mem_univ b)).trans
    (Finset.le_sup (f := fun l => Finset.univ.sup (tap l)) (Finset.mem_univ z.1))

theorem markers267 [Z.WindowLaws] {t : ℝ} (ht : t ≤ (G:ℝ)^300) :
    ((pieceMarkers228 d p a c).read Z).UB (leaves267 d p a c Z t)
      (Asymptotic.const Z.U ((batch G:ℝ) * allLength267 d p a c * ((G:ℝ)^300 - t))) := by
  rw [pieceMarkers228,Test.read_add,allLength267,mul_add,add_mul,map_add]
  exact ((windows267 d p a c Z ht p.κ₀ p.pos (now d p c)).sup
    (windows267 d p a c Z ht 1 one_pos (p.old a))).mono le_rfl (sup_le le_rfl le_rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.windows267
#print axioms Erdos366.Skeleton.Neutral.markers267
