import SK181AuxTransmit
import OAI.NumberTheory.Beal.WindowProtocol.Main

/- Signed window prices. Adapted from WindowProtocol/Main.lean, signed page calculation.
   All calculations use the original tests and laboratories. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7600
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Zoom
open Cone WindowPrice OAI.NumberTheory.Transcendence.Arith Asymptotic Filter

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : System e} (Z : Zoom S)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)
variable {v : FinPlace K} {κ h : ℝ}
variable (hf : SensorFormula)
include hf

private lemma near_bid (e : K →+* F) (v : FinPlace K) (κ : ℝ) (hh : 0 < h)
    (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (live : Bool) (L : ScaledModel v κ) (b : L.I → ℝ),
      (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ a : Arena F L.B, a.emb.comp e = L.emb →
        (∀ k, a.Generic (L.lab k).toPriceAt) →
        Near (P.bid h δ β live e L a b T - P.baseline h T L b)
          ((if live then P.cost L δ else 0) - P.correction v κ β) ε := by
  filter_upwards [(hf P).1 v κ hh δ β hε] with T ht
  intro live L b hb a he ha
  unfold Mux.bid
  simp_rw [PowerPrice.Rig.bid_eq _ (ha _)]
  exact ht live L b hb e a.emb he
    (fun k => PowerPrice.vars (P.Assign (b k)) a (PowerPrice.wt (P.score h T δ β) (L.b k)))
    (fun k => PowerPrice.av_vars (ha k) _)

variable (hs : S.Valid)
include hs

/-- Baseline in a particular cold laboratory. -/
private def bench (v : FinPlace K) (T : ℝ) : Asymptotic Z.U :=
  P.baseline 1 T (Z.coldLab v) (fun k => Z.b k)

private lemma ice (v : FinPlace K) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) :
    Tracks (fun T => P.frozen 1 δ β true Z T - bench Z P v T)
      (P.cost (Z.coldLab v) δ - P.correction v 0 β) := by
  intro ε hε
  rw [P.frozen_eq _ _ _ _ _ hs v]
  filter_upwards [near_bid P hf e v 0 one_pos δ β hε] with T ht
  exact ht true (Z.coldLab v) (fun k => Z.b k)
    ⟨1, one_pos, fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.cold v k))

private lemma ice₀ (v : FinPlace K) (δ : D → ℝ) :
    Tracks (fun T => P.frozen 1 δ 0 true Z T - bench Z P v T)
      (P.cost (Z.coldLab v) δ) := by
  simpa [Mux.correction] using ice Z P hf hs v δ 0

variable [UnivBose]

omit hf [Finite X] [Nonempty X] in
private lemma bench_warm (v₀ : FinPlace K) (hk : 0 < κ) (z : Z.Z v κ) (T : ℝ) :
    bench Z P v₀ T = P.baseline 1 T (Z.thermalLab hk z) (fun k => Z.b k) := by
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

private lemma melt (v₀ v : FinPlace K) (hk : 0 < κ) (δ : D → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      Near (P.warm 1 δ 0 true Z z T - bench Z P v₀ T)
        (P.cost (Z.thermalLab hk z) δ - P.dues κ v) ε := by
  filter_upwards [near_bid P hf e v κ one_pos δ 0 hε] with T ht
  intro z
  have hc : P.correction v κ 0 = P.dues κ v := by
    simp [Mux.correction, Mux.dues, Win.slope]
  rw [← hc, bench_warm Z P hs v₀ hk z, P.warm_eq _ _ _ _ _ hk z]
  exact ht true (Z.thermalLab hk z) (fun k => Z.b k)
    ⟨1, one_pos, fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.pr z k))


variable [Costs] [Degree.PenaltyTheory]

theorem signed181 (v₀ : FinPlace K) {V : Finset (FinPlace K)} (hc : P.Covered V)
    {κ : ℝ} (hk : 0 < κ) :
    ∑ v ∈ V, v.place.weight * (P.cost (Z.coldLab v₀) 0 -
        Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0)) ≤
      P.cost (Z.coldLab v₀) (P.discount181 κ) - P.cost (Z.coldLab v₀) 0 +
       κ * P.fee181 := by
    let C (δ) := P.cost (Z.coldLab v₀) δ
    suffices ∑ v ∈ V, v.place.weight * Z.mean v κ
        (fun z => C 0 - P.cost (Z.thermalLab hk z) 0) ≤ C (P.discount181 κ) - C 0 + κ * P.fee181 by
      simpa only [Mean.sub, Mean.const] using this
    refine P.transmit181 Z v₀ hs hc hk _ ?_ ?_ _ ?_
    · intro v _
      obtain ⟨M,h⟩ := (hf P).2 v κ 0
      exact (Mean.Bdd.const _).sub ⟨M,fun _ => h _⟩
    · intro v _ ε hε
      filter_upwards [ice₀ Z P hf hs v₀ 0 _ (half_pos hε),
        melt Z P hf hs v₀ v hk 0 (half_pos hε)] with T hc hw
      intro z
      rw [sub_add]
      exact hc.diff (hw z)
    · intro α σ
      have he : P.correction v₀ 0 (P.beta181 κ α σ) = P.offset181 κ α σ := by
        simp [Mux.correction, Mux.offset181]
      rw [sub_right_comm, ← he]
      exact (ice Z P hf hs v₀ (P.discount181 κ) (P.beta181 κ α σ)).diff (ice₀ Z P hf hs v₀ 0)

end OAI.NumberTheory.Beal.Gauss.Zoom
end

#print axioms OAI.NumberTheory.Beal.Gauss.Zoom.signed181
