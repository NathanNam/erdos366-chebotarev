import SK209Raw
import SK197Stage

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

variable {K F ν X Λ : Type} [Field K] [NumberField K] [Fintype Λ] [Nonempty Λ] [Field F] [NumberField F] [Finite ν] [Fintype X] [Nonempty X]
    (D : PairData181) (i : K →+* F) (e : F →+* Qbar)
    (χ : Λ → ν → F) (hχ : ∀ j, phases209 (χ j)) (T : Gauss.Trial F ν X)
    (W : InfinitePlace F → X → T.gears.idx → MvPolynomial (Option ν) F)
    {κ b ε : ℝ} (hk : 0 < κ) (hb : 0 < b) (hε : 0 < ε)
    (w f : ν → ℝ) (s : InfinitePlace F → ν → ℝ) (M H : InfinitePlace F → ℝ)
    (C : ℝ)
variable (B : InfinitePlace F → Body (system196 D i e).cold.lab X)
    (he : ∀ v x, atOne (W v x) = T.gears.coeff x)
    (hc : ∀ v, (deform197 T (W v)).mapCoeff ((system196 D i e).arena.eval (pad w + fun o : Option ν => (κ/b) * o.elim (-M v) (s v))) ∈ (B v).lower)
    (ha : ∀ (v : InfinitePlace F) (z : Option ν → ℂ),
      (∀ j, ‖z j‖ = Real.exp (j.elim (-M v) (fun l => s v l - b * f l))) →
      ∃ g : Λ → X → ℝ, (∀ j x, 0 ≤ g j x + C) ∧ (𝔼 j, 𝔼 x, g j x) ≤ H v ∧
        ∀ j x, (∑ᶠ k, ‖MvPolynomial.eval₂Hom v.embedding
          (fun o => v.embedding (lift209 (χ j) o) * z o) (W v x k)‖^2) ≤ Real.exp (2*g j x))
    (V : Finset (FinPlace K))
variable [cost : Costs]
include cost
set_option maxHeartbeats 9200000
set_option maxRecDepth 10000
include hχ hk hb hε he hc ha

/-- A rear stage with a two-state deformation and potentially different
cold dominating bodies at the infinite places. No unit for W is needed. -/
theorem stage209 (R : Rows X) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in atTop,
      let J := T.stage (system196 D i e).arena R r
      let c := J (system196 D i e).cold w - δ
      (∑ v ∈ V, v.place.weight * (c - (system196 D i e).mean v (κ/b)
        (fun y => J ((system196 D i e).lab y) w))) ≤
      ∑ v : InfinitePlace F, (Place.inf v).weight *
        ((κ/b) * (Real.log (Nat.card X)/2 + (1+δ)*H v + δ*C) +
        (((Body.view (system196 D i e).cold.lab T.tap + B v).backed R r).ord - r*R.base - c) +
        (κ/ε) * (J (system196 D i e).cold (w + (-ε) • f) - c)) := by
  let P := system196 D i e
  have hp : Gauss.Core P := core196 D _ _
  filter_upwards [Costs.concentration R (T.body_sep P.arena P.cold w) δ hδ] with r hr
  obtain ⟨n,U,hn,hU,hcold,htyp⟩ := hr
  let :=  Fintype.ofFinite (T.batchTape R r U).idx
  let L := (T.batchTape R r U).lay
  let S := (T.batchTape R r U).total
  let W' : InfinitePlace F → (T.batchTape R r U).idx → MvPolynomial (Option ν) F := fun v => (tape197 T (W v) R r U).total
  let H' := fun v => Real.log (Nat.card X)/2 + (1+δ)*H v + δ*C
  have a (v : InfinitePlace F) (z : Option ν → ℂ)
      (hz : ∀ j, ‖z j‖ = Real.exp (j.elim (-M v) (fun l => s v l - b * f l))) :
      ∏ j, Real.sqrt (∑ x, ‖MvPolynomial.eval₂ v.embedding
        (fun o => v.embedding (lift209 (χ j) o) * z o) (W' v x)‖^2) ≤
        Real.exp (Fintype.card Λ * ((n:ℝ) * H' v)) := by
    obtain ⟨g,hg,hg',h⟩ := ha v z hz
    let := Fintype.ofFinite T.gears.idx
    let : Fintype (tape197 T (W v) R r U).idx :=
      (inferInstance : Fintype (T.batchTape R r U).idx)
    refine normMean209 _ (fun _ => Real.sqrt_nonneg _) (fun j => 𝔼 x, g j x)
      (H := H v) (C := C) (A := Real.log (Nat.card X)/2) (n := (n:ℝ))
      (by positivity) hδ hg' ?_
    intro j
    exact norm197 (deform197 T (W v)) (T.listen R r) (T.listen_sep R r)
      U htyp v.embedding (fun o => v.embedding (lift209 (χ j) o) * z o)
      (g j) C (hg j) (fun x => by
        simpa only [finsum_eq_sum_of_fintype] using h j x)
  have hraw := phasedRaw209 D i e χ hχ L S (T.batchTape_ne R r hU) (T.batchTape_int R r U)
    W' (fun v => tapeOne197 T (W v) R r U (he v)) hk hb hε w f s M
    (fun v => (n:ℝ) * H' v) a V
  let J := T.stage P.arena R r
  let c := J P.cold w - δ
  let g := fun (p : PriceAt P.B) (w' : ν → ℝ) => p.price.real L (P.arena.eval w' ∘ S)
  let A' := fun v => P.cold.price.real L (P.arena.eval (pad w + fun o : Option ν => (κ/b) * o.elim (-M v) (s v)) ∘ W' v)
  let b' := fun v => ((Body.view P.cold.lab T.tap + B v).backed R r).ord - r*R.base
  have hnormal (p : PriceAt P.B) (w' : ν → ℝ) :
      g p w' = (((T.body P.arena p w').backed R r).batch U).ord :=
    (T.batchTape_ord R r P.arena p w' U).symm
  have hbase : (n:ℝ) * (c + r*R.base) ≤ g P.cold w := by
    rw [hnormal]
    refine le_trans (le_of_eq ?_) hcold
    simp only [c,J,Trial.stage]
    ring
  have hu (p : PriceAt P.B) (w' : ν → ℝ) :
      g p w' - g P.cold w ≤ n * (J p w' - c) := by
    have h := (hnormal p w').le.trans (Costs.ord_batch_le _ _ _ hU)
    refine (sub_le_sub h hbase).trans_eq ?_
    simp only [J,Trial.stage]
    ring
  refine transfer209 P V (div_nonneg hk.le hε.le) (Nat.cast_pos.mpr hn)
    (fun p => g p w) (fun p => J p w) c H' A' b'
    (g P.cold (w + (-ε) • f)) (J P.cold (w + (-ε) • f))
    (fun v => hp.bdd_real L (P.arena.eval w ∘ S) v _)
    (fun v => hp.bounded_stage T R r v _ w)
    (fun _ _ => hu _ _) ?_ (hu _ _) hraw
  intro v
  have hh : A' v ≤ n * ((Body.view P.cold.lab T.tap + B v).backed R r).ord :=
    rawCold197 T.tap (B v) (deform197 T (W v)) (P.arena.eval (pad w + fun o : Option ν => (κ/b) * o.elim (-M v) (s v))) R r (hc v)
      hU (tapeEval197 T (W v) R r U (he v) hU hp.cold_good (pad w + fun o : Option ν => (κ/b) * o.elim (-M v) (s v)))
  refine (sub_le_sub hh hbase).trans_eq ?_
  unfold b'
  ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stage209
