import SK175Cross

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

open WindowPrice
variable (a : Plan d G) (z w : L × Gal(E/ℚ) × Band)

theorem rawPair175 (φ : E →+* ℂ) (hne : z.2.1 ≠ w.2.1)
    (hφ : z.2.1 = partner φ w.2.1) (hz : reciprocal d a z = (1,2))
    (hw : reciprocal d a w = (1,2)) :
    rawAt d a {z,w} φ = rawOne (1,2) - rawBetween (1,2) (-2,-1)/2 := by
  have hn : z ≠ w := fun e => hne (congrArg (fun q : L × Gal(E/ℚ) × Band => q.2.1) e)
  have hφ' : w.2.1 = partner φ z.2.1 := by rw [hφ, partner_involutive]
  simp only [rawAt, Finset.sum_insert (Finset.notMem_singleton.mpr hn),
    Finset.sum_singleton, hz, hw, ite_true, ite_eq_right hn, ite_eq_right hn.symm,
    ite_eq_right hne, ite_eq_right hne.symm, ite_eq_left hφ, ite_eq_left hφ']
  ring

/-- Effect on the actual grouped charge, conditional only on this
shape and the size. This lemma asserts no existence of a calibration. -/
theorem currentPair175 (i : ↥d.positiveMass) (l : L) (α : Fin a.A)
    (hu : (a.current i).filter (fun r => r.1 = l) = {z,w})
    (hne : z.2.1 ≠ w.2.1) (hφ : ∀ φ : E →+* ℂ, z.2.1 = partner φ w.2.1)
    (hz : reciprocal d a z = (1,2)) (hw : reciprocal d a w = (1,2))
    (hy : 100 ≤ Real.sqrt (1+(rmsCap d a α i l)^2)) :
    let y := Real.sqrt (1+(rmsCap d a α i l)^2)
    currentCharge d a α i l + (a.tag l).mass * batch G * (1/200) <
      (a.tag l).mass * batch G * (2 * (WindowPrice.psi (1/2) + Real.log (y^2) / 2)) := by
  have hn : z ≠ w := fun e => hne (congrArg (fun q : L × Gal(E/ℚ) × Band => q.2.1) e)
  have he : Fintype.card (E →+* ℂ) = Module.finrank ℚ E := by
    rw [NumberField.Embeddings.card]
  have hav : (∑ φ : E →+* ℂ, rawAt d a {z,w} φ) / Module.finrank ℚ E =
      rawOne (1,2) - rawBetween (1,2) (-2,-1)/2 := by
    simp_rw [fun φ => rawPair175 d a z w φ hne (hφ φ) hz hw]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he, mul_div_cancel_left₀]
    exact ne_of_gt (Nat.cast_pos.mpr (Module.finrank_pos))
  have hm := mul_pos (a.tag l).mass_pos (batch_pos G)
  dsimp only
  unfold currentCharge
  rw [hu]
  dsimp only
  rw [ite_eq_left (Finset.insert_nonempty _ _), hav, ← mul_add]
  apply (mul_lt_mul_iff_right₀ hm).mpr
  rw [Finset.sum_insert (Finset.notMem_singleton.mpr hn), Finset.sum_singleton,
     hz, hw, Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hn),
     Finset.card_singleton]
  convert pairGap175 _ hy using 1
  norm_num

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rawPair175
#print axioms Erdos366.Skeleton.Neutral.currentPair175
