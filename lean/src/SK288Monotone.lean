import SK287Wire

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


open Gauss PowerPrice Finset
attribute [local instance] Cone.costs
variable {D X L₀ A B : Type} {ι : D → Type} [Field A] [Field B]
  [Fintype D] [∀ s, Fintype (ι s)] [Finite X] [Nonempty X] [Finite L₀]
  (R : Rig A X ι) (path : ∀ s, ι s → Finset L₀)

/-- The phase variables may be shared along arbitrary paths. The
monotone charge still shrinks every series coefficient separately. -/
theorem monotone288 {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
    (w : ∀ s, ι s → ℝ) (u : L₀ → ℝ)
    {f : D → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) (hm : ∀ s, Monotone (f s)) :
    (lifted287 R path).price a p (weight287 path w u f) ≤
      (lifted287 R path).price a p (weight287 path w u 0) := by
  rw [charge287 R path ha w u hf,charge287 R path ha w u (f:=0) (fun _ => rfl)]
  refine Costs.cost_mono R.env (R.sep_body ..) (R.sep_body ..)
    (add_le_add le_rfl (sum_le_sum fun s _ => Leg.atSite_mono ?_ _))
  apply (Leg.gen_series_card p.lab _ (hf s)).le
  intro k
  exact p.lab.shrink_scl ((hf s).ge.trans (hm s (Nat.zero_le _)))
    ((Leg.gen_series_card _ _ (pen := 0) rfl).mem k)

/-- Removing the charges costs at most one cold price difference
per finite place, with the same place weights as in the debit. -/
theorem transfer288 {K : Type} [Field K] [NumberField K] {e : K →+* A}
    {S : Gauss.System e} (h : S.Valid) (V : Finset (FinPlace K))
    {t : ℝ} (ht : 0 < t) (w : ∀ s, ι s → ℝ) (u : L₀ → ℝ)
    {f : D → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) (hm : ∀ s, Monotone (f s)) :
    (∑ v ∈ V, v.place.weight * S.mean v t (S.loss (lifted287 R path) (weight287 path w u 0))) ≤
      (∑ v ∈ V, v.place.weight * S.mean v t (S.loss (lifted287 R path) (weight287 path w u f))) +
      (∑ v ∈ V, v.place.weight) *
        (S.coldPrice (lifted287 R path) (weight287 path w u 0) -
         S.coldPrice (lifted287 R path) (weight287 path w u f)) := by
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  rw [add_comm, ← sub_le_iff_le_add, ← map_sub]
  apply (S.mean v t).le_const ((h.bdd _ _ _ ht).sub (h.bdd _ _ _ ht))
  intro s
  rw [Pi.sub_apply, Gauss.System.loss, Gauss.System.loss, sub_sub_sub_comm]
  exact sub_le_self _ (sub_nonneg.mpr (monotone288 R path (S.generic_lab s) w u hf hm))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.monotone288
#print axioms Erdos366.Skeleton.Neutral.transfer288
