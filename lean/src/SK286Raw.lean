import SK282End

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


open Finset
open scoped BigOperators

/-- Only a paired embedding receives the reflected interaction. -/
def target286 (b : Prop) (q t m n y : ℝ) : ℝ :=
  if b then target259 q t m n y
  else target259 q t m n y + rawBetween (q,q+m) (-(t+n),-t)/2

theorem hom286 (b : Prop) {u q t m n : ℝ} (hu : 0 < u) (hq : 0 < q) (ht : 0 < t)
    (hm : 0 < m) (hn : 0 < n) (y : ℝ) :
    target286 b (u*q) (u*t) (u*m) (u*n) y + terminal259 (u*q) (u*t) =
    u * (target286 b q t m n y + terminal259 q t) := by
  unfold target286
  split
  · exact hom260 hu hq ht hm hn y
  · rw [reflectHom260 hu hq ht hm hn]
    linarith only [hom260 hu hq ht hm hn y]

/-- This evaluation uses the reflected kernel exactly where the two
labels are partners. No common conjugation over all embeddings is assumed. -/
theorem charge286 (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L)
    (z w : L × Gal(E/ℚ) × Band) {q t m n : ℝ}
    (hu : (p.current i).filter (fun r => r.1 = l) = {z,w})
    (hne : z.2.1 ≠ w.2.1)
    (hz : reciprocal d p z = (q,q+m)) (hw : reciprocal d p w = (t,t+n)) :
    let y := Real.sqrt (1+(rmsCap d p a i l)^2)
    currentCharge d p a i l = (p.tag l).mass * batch G *
      (𝔼 φ : E →+* ℂ, target286 (z.2.1 = partner φ w.2.1) q t m n y) := by
  intro y
  have hn : z ≠ w := fun e => hne (congrArg (fun u : L × Gal(E/ℚ) × Band => u.2.1) e)
  have he : Fintype.card (E →+* ℂ) = Module.finrank ℚ E := NumberField.Embeddings.card E ℂ
  have point (φ : E →+* ℂ) : target286 (z.2.1 = partner φ w.2.1) q t m n y =
      rawAt d p {z,w} φ + (m+n)/2 * Real.log (y^2+jointConstant*y) := by
    by_cases hφ : z.2.1 = partner φ w.2.1
    · rw [target286,ite_eq_left hφ,reflectedRaw244 d p z w φ hne hφ hz hw]
      rfl
    have hφ' : w.2.1 ≠ partner φ z.2.1 := fun h => hφ (by rw [h,partner_involutive])
    simp only [target286,ite_eq_right hφ,target259,rawAt,
      Finset.sum_insert (Finset.notMem_singleton.mpr hn),Finset.sum_singleton,hz,hw,
      ite_true,ite_eq_right hn,ite_eq_right hn.symm,ite_eq_right hne,ite_eq_right hne.symm,
      ite_eq_right hφ']
    ring
  simp_rw [point]
  rw [expect_add_distrib,Fintype.expect_const,expect_eq_sum_div_card,card_univ,he]
  unfold currentCharge
  rw [hu]
  dsimp only
  rw [ite_eq_left (Finset.insert_nonempty _ _),
    Finset.sum_insert (Finset.notMem_singleton.mpr hn),Finset.sum_singleton,
    hz,hw,Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hn),Finset.card_singleton]
  norm_num [y]

omit [IsGalois ℚ E] in
/-- The second window has its own pooled bound, also when the first
label is unrelated to it at some embeddings. -/
theorem other286 (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L)
    (z w : L × Gal(E/ℚ) × Band)
    (tap : WindowPrice.TapList (p.pkt a (.inl (.inl i))).Ω)
    (top : Fin 2 × Fin (batch G) → ℝ) :
    let R := solo282 d p a i l z w tap top
    (𝔼 k : Fin (batch G), 𝔼 φ : E →+* ℂ, 𝔼 r, ‖φ ((R.win (1,k)).x r : E)‖^2) + 1 ≤
      Real.sqrt (1+(rmsCap d p a i l)^2)^2 := by
  have : Nonempty (Fin (batch G)) := Fin.pos_iff_nonempty.mp (Nat.cast_pos.mp (batch_pos G))
  have h := batch261 d p a i l w.2.1
  simp_rw [exact261] at h
  rw [expect_add_distrib,Fintype.expect_const] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.target286
#print axioms Erdos366.Skeleton.Neutral.hom286
#print axioms Erdos366.Skeleton.Neutral.charge286
#print axioms Erdos366.Skeleton.Neutral.other286
