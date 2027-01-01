import SK590End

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
set_option maxHeartbeats 3500000
set_option maxRecDepth 21000
variable (p : Plan d G)
  (s : Gal(E/ℚ) → Prop) (z : Gal(E/ℚ) → L × Gal(E/ℚ) × Band)
  (h : ∀ (φ : E →+* ℂ) g, s (partner φ g) ↔ ¬ s g)
  (hz : ∀ g, (z g).2.1 = g)


variable {q t m n : ℝ}
  (h₀ : ∀ g, s g → reciprocal d p (z g) = (q,q+m))
  (h₁ : ∀ g, ¬s g → reciprocal d p (z g) = (t,t+n))

include h hz h₀ h₁

theorem charge591 (a : Fin p.A) (i : ↥d.positiveMass) (l : L)
    (hu : (p.current i).filter (fun r => r.1 = l) = univ.image z)
    (hm : 0 < m) (hn : 0 < n) (Y : ℝ) (hy : 1 ≤ Y)
    (hy' : Y^2 + jointConstant * Y ≤
      (Real.sqrt (1 + rmsCap d p a i l ^ 2))^2 + jointConstant *
        ((Fintype.card Gal(E/ℚ) : ℝ) - 1) * Real.sqrt (1 + rmsCap d p a i l ^ 2)) :
    (p.tag l).mass * batch G * ((Fintype.card Gal(E/ℚ) : ℝ)/2 *
      target286 True q t m n Y) ≤ currentCharge d p a i l := by
  let τ : E →+* ℂ := Classical.ofNonempty
  have hi : Function.Injective z := fun g w he =>
    (hz g).symm.trans ((congrArg (fun u : L × Gal(E/ℚ) × Band => u.2.1) he).trans (hz w))
  have hc : (univ.image z).card = Fintype.card Gal(E/ℚ) := by
    rw [card_image_of_injective _ hi,card_univ]
  have hne : (univ.image z).Nonempty := univ_nonempty.image z
  have he : Fintype.card (E →+* ℂ) = Module.finrank ℚ E := NumberField.Embeddings.card E ℂ
  have ha : (∑ φ : E →+* ℂ, rawAt d p (univ.image z) φ) / Module.finrank ℚ E =
      rawAt d p (univ.image z) τ := by
    rw [← he,← card_univ,← expect_eq_sum_div_card]
    simp only [raw590 d p s z h hz h₀ h₁,Fintype.expect_const]
  unfold currentCharge
  rw [hu]
  dsimp only
  rw [ite_eq_left hne,hc,ha,raw590 d p s z h hz h₀ h₁,
    width590 d p s z h hz h₀ h₁ τ,target286,ite_eq_left trivial,target259]
  have hypos : 0 < Y := zero_lt_one.trans_le hy
  have hlog := Real.log_le_log (by unfold jointConstant; positivity) hy'
  have hm' := (p.tag l).mass_pos
  have hbatch : (0:ℝ) < batch G := batch_pos G
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos hm' hbatch).le
  have hmul := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ ((Fintype.card Gal(E/ℚ) : ℝ)/2 * (m+n))/2 by positivity)
  linarith only [hmul]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.charge591
