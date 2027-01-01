import SK258Ice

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


open WindowPrice Asymptotic
attribute [local instance] Cone.costs
variable {K : Type} [Field K] [NumberField K]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)
  {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)

/-- Transfer the warm estimate to the same baseline used in ice258.
Unit denominators eliminate the residual slope at every place. -/
theorem melt260 (hs : S.Valid) (v₀ v : FinPlace K) {κ : ℝ} (hk : 0 < κ)
    (hd : ∀ i, (P.win i).d = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      Near (P.warm 1 0 0 true Z z T -
        (show Asymptotic Z.U from P.baseline 1 T (Z.coldLab v₀) (fun k => Z.b k)))
        (P.cost (Z.thermalLab hk z) 0) ε := by
  have := bose
  have := profiles
  have := univBose
  filter_upwards [(WindowPrice.sensorFormula P).1 v κ one_pos 0 0 hε] with T ht
  intro z
  have hb : (show Asymptotic Z.U from P.baseline 1 T (Z.coldLab v₀) (fun k => Z.b k)) =
      (show Asymptotic Z.U from P.baseline 1 T (Z.thermalLab hk z) (fun k => Z.b k)) := by
    change Asymptotic.mk Z.U (fun k =>
        P.baseCost 1 T (Z.b k) (fun I => ((Z.coldLab v₀).lab k).μ I (Z.b k))) =
      Asymptotic.mk Z.U (fun k =>
        P.baseCost 1 T (Z.b k) (fun I => ((Z.thermalLab hk z).lab k).μ I (Z.b k)))
    apply congrArg
    funext k
    have he := UnivBose.μ_eq hs (Z.t_pos k) (div_pos hk (Z.b_pos_real k))
      (Z.cold v₀ k) (Z.pr z k)
      ((Z.coldLab v₀).lab k) ((Z.thermalLab hk z).lab k) rfl rfl
    erw [he]
    rfl
  have h (L : ScaledModel v κ) (b : L.I → ℝ)
      (hb' : ∃ g > 0, ∀ k, L.b k = g * b k)
      (a : Gauss.Arena F L.B) (he : a.emb.comp e = L.emb)
      (ha : ∀ k, a.Generic (L.lab k).toPriceAt) :
      Near (P.bid 1 0 0 true e L a b T - P.baseline 1 T L b)
        (P.cost L 0 - P.correction v κ 0) ε := by
    unfold Mux.bid
    simp_rw [PowerPrice.Rig.bid_eq _ (ha _)]
    exact ht true L b hb' e a.emb he
      (fun k => PowerPrice.vars (P.Assign (b k)) a
        (PowerPrice.wt (P.score 1 T 0 0) (L.b k))) (fun k => PowerPrice.av_vars (ha k) _)
  have hc : P.correction v κ 0 = 0 := by simp [Mux.correction, Win.slope, hd]
  rw [hb, P.warm_eq _ _ _ _ _ hk z]
  have H := h (Z.thermalLab hk z) (fun k => Z.b k)
    ⟨1,one_pos,fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.pr z k))
  rw [hc, sub_zero] at H
  exact H

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.melt260
