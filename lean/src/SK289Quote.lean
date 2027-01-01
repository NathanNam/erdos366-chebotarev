import SK287End
import SK285End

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

open PowerPrice Gauss
set_option maxHeartbeats 7500000

def active289 (T r : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) :=
  weight287 (X:=P.Assign r) (chain287 P) (wt (P.score 1 T δ β) r)
    (increment287 (edgeScores287 P T r β)) 0

def cold289 (T : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) :=
  mk Z.U fun j => S.coldPrice (lifted287 (P.rig e 1 T true (Z.b j)) (chain287 P))
    (active289 P T (Z.b j) δ β)

def warm289 (T : ℝ) {v : FinPlace K} {κ : ℝ} (z : Z.Z v κ) :=
  mk Z.U fun j => (lifted287 (P.rig e 1 T true (Z.b j)) (chain287 P)).price
    S.arena (S.lab (Z.pr z j)) (active289 P T (Z.b j) 0 0)

/-- The sensor formula applies to the products because their sizes
are right at every sample of the laboratory. -/
theorem quote289 (v : FinPlace K) (κ : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ (L : ScaledModel v κ) (a : Arena F L.B),
      a.emb.comp e = L.emb → (∀ k, a.Generic (L.lab k).toPriceAt) →
      Near ((mk L.u fun k => (lifted287 (P.rig e 1 T true (L.b k)) (chain287 P)).price
        a (L.lab k).toPriceAt (active289 P T (L.b k) δ β)) - P.baseline 1 T L L.b)
        (P.cost L δ - P.correction v κ β) ε := by
  have := bose
  have := profiles
  filter_upwards [(WindowPrice.sensorFormula P).1 v κ one_pos δ β hε] with T ht
  intro L a he ha
  unfold active289
  simp_rw [charge287 _ (chain287 P) (ha _) _ _ (f:=0) (fun _ => rfl)]
  exact ht true L L.b ⟨1,one_pos,fun _ => (one_mul _).symm⟩ e a.emb he
    (fun k => vars287 (X:=P.Assign (L.b k)) (chain287 P) a (wt (P.score 1 T δ β) (L.b k))
      (increment287 (edgeScores287 P T (L.b k) β)))
    (fun k => modulus287 (X:=P.Assign (L.b k)) (chain287 P) (ha k) _ _)

theorem ice289 (hs : S.Valid) (v : FinPlace K) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) :
    Tracks (fun T => cold289 Z P T δ β -
      (show Asymptotic Z.U from P.baseline 1 T (Z.coldLab v) (fun k => Z.b k)))
      (P.cost (Z.coldLab v) δ - P.correction v 0 β) := by
  intro ε hε
  filter_upwards [quote289 (e:=e) P v 0 δ β hε] with T ht
  have hg := ht (Z.coldLab v) S.arena rfl (fun k => S.generic_lab (Z.cold v k))
  have he := mk_eq.mpr (Z.loss_cold hs v
    (fun n => lifted287 (P.rig e 1 T true n) (chain287 P))
    (fun n => active289 P T n δ β))
  unfold cold289
  rw [he]
  exact hg

theorem melt289 (hs : S.Valid) (v₀ v : FinPlace K) {κ : ℝ} (hk : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      Near (warm289 Z P T z -
        (show Asymptotic Z.U from P.baseline 1 T (Z.coldLab v₀) (fun k => Z.b k)))
        (P.cost (Z.thermalLab hk z) 0 - P.dues κ v) ε := by
  have := univBose
  filter_upwards [quote289 (e:=e) P v κ 0 0 hε] with T ht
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
  have hc : P.correction v κ 0 = P.dues κ v := by simp [Mux.correction,Mux.dues,Win.slope]
  rw [hb,← hc]
  exact ht (Z.thermalLab hk z) S.arena rfl (fun k => S.generic_lab (Z.pr z k))

theorem difference289 (hs : S.Valid) (v : FinPlace K) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) :
    Tracks (fun T => cold289 Z P T δ β - cold289 Z P T 0 0)
      (P.cost (Z.coldLab v) δ - P.cost (Z.coldLab v) 0 -
        (∑ i, P.weight i * ∑ j, Sensor.prob (P.base i) j * β i j)) := by
  simpa [Mux.correction, Win.slope, sub_right_comm] using
    (ice289 Z P hs v δ β).diff (ice289 Z P hs v 0 0)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.active289
#print axioms Erdos366.Skeleton.Neutral.cold289
#print axioms Erdos366.Skeleton.Neutral.warm289
#print axioms Erdos366.Skeleton.Neutral.quote289
#print axioms Erdos366.Skeleton.Neutral.ice289
#print axioms Erdos366.Skeleton.Neutral.melt289
#print axioms Erdos366.Skeleton.Neutral.difference289
