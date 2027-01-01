import SK175Pair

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


/-- Exchanging two reflected labels leaves their mutual charge unchanged.
The middle terms in the four-endpoint formula exchange places. -/
theorem crossSwap244 (a b c d : ℝ) :
    rawBetween (c,d) (-b,-a) = rawBetween (a,b) (-d,-c) := by
  unfold rawBetween
  dsimp only
  rw [show -a-c = -c-a by ring, show -a-d = -d-a by ring,
      show -b-c = -c-b by ring, show -b-d = -d-b by ring]
  ring

theorem reflectedRaw244 (p : Plan d G) (z w : L × Gal(E/ℚ) × Band)
    (φ : E →+* ℂ) {q t m n : ℝ} (hne : z.2.1 ≠ w.2.1)
    (hφ : z.2.1 = partner φ w.2.1)
    (hz : reciprocal d p z = (q,q+m)) (hw : reciprocal d p w = (t,t+n)) :
    rawAt d p {z,w} φ =
      (rawOne (q,q+m) + rawOne (t,t+n))/2 - rawBetween (q,q+m) (-(t+n),-t)/2 := by
  have hn : z ≠ w := fun e => hne (congrArg (fun u : L × Gal(E/ℚ) × Band => u.2.1) e)
  have hφ' : w.2.1 = partner φ z.2.1 := by rw [hφ, partner_involutive]
  simp only [rawAt, Finset.sum_insert (Finset.notMem_singleton.mpr hn),
    Finset.sum_singleton, hz, hw, ite_true, ite_eq_right hn, ite_eq_right hn.symm,
    ite_eq_right hne, ite_eq_right hne.symm, ite_eq_left hφ, ite_eq_left hφ']
  rw [crossSwap244 q (q+m) t (t+n)]
  ring

/-- The actual grouped charge for two labels paired at every embedding.
Their positive reciprocal intervals need not have equal endpoints. -/
theorem charge244 (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L)
    (z w : L × Gal(E/ℚ) × Band) {q t m n : ℝ}
    (hu : (p.current i).filter (fun r => r.1 = l) = {z,w})
    (hne : z.2.1 ≠ w.2.1) (hφ : ∀ φ : E →+* ℂ, z.2.1 = partner φ w.2.1)
    (hz : reciprocal d p z = (q,q+m)) (hw : reciprocal d p w = (t,t+n)) :
    let y := Real.sqrt (1+(rmsCap d p a i l)^2)
    currentCharge d p a i l = (p.tag l).mass * batch G *
      ((rawOne (q,q+m)+rawOne (t,t+n))/2 - rawBetween (q,q+m) (-(t+n),-t)/2 +
        (m+n)/2 * Real.log (y^2+jointConstant*y)) := by
  have hn : z ≠ w := fun e => hne (congrArg (fun u : L × Gal(E/ℚ) × Band => u.2.1) e)
  have he : Fintype.card (E →+* ℂ) = Module.finrank ℚ E := NumberField.Embeddings.card E ℂ
  have hav : (∑ φ : E →+* ℂ, rawAt d p {z,w} φ) / Module.finrank ℚ E =
      (rawOne (q,q+m)+rawOne (t,t+n))/2 - rawBetween (q,q+m) (-(t+n),-t)/2 := by
    simp_rw [fun φ => reflectedRaw244 d p z w φ hne (hφ φ) hz hw]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he, mul_div_cancel_left₀]
    exact ne_of_gt (Nat.cast_pos.mpr Module.finrank_pos)
  dsimp only
  unfold currentCharge
  rw [hu]
  dsimp only
  rw [ite_eq_left (Finset.insert_nonempty _ _), hav,
    Finset.sum_insert (Finset.notMem_singleton.mpr hn), Finset.sum_singleton,
    hz, hw, Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hn), Finset.card_singleton]
  norm_num

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.crossSwap244
#print axioms Erdos366.Skeleton.Neutral.reflectedRaw244
#print axioms Erdos366.Skeleton.Neutral.charge244
