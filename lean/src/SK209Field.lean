import SK196ReadAny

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

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    {ν X : Type} [Finite ν] [Fintype X]

/-- Compute the global budget over the coefficient field F. The
conditional selection can instead use the base K because the loss
function lives over the rational primes before conditioning. -/
theorem fieldBound209 (D : PairData181) {t : ℝ} (ht : 0 < t)
    (i : K →+* F) (e : F →+* Qbar)
    (L : Layout Plane X) (T : X → MvPolynomial ν F)
    (hn : T ≠ 0) (hi : ∀ x d, IsIntegral ℤ ((T x).coeff d))
    (w : ν → ℝ) (p : InfinitePlace F → Present F X ν)
    (hp : ∀ v, admissible T t v (p v))
    (U : Finset (FinPlace ℚ)) (V : ∀ u : FinPlace ℚ, Finset (PPlace K u.resPrime.val)) :
    let C := coldRead181 D e L T w
    (∑ u ∈ U, ∑ z ∈ V u, z.val.place.weight *
      (C - (D.warm (e.comp i) u z ht).mean (fun s =>
        ((D.warm (e.comp i) u z ht).box.lab s).price.real L
          (D.r.arena.eval w ∘ MvPolynomial.map e ∘ T)))) ≤
      ∑ v : InfinitePlace F, (Place.inf v).weight * (t * (p v).M + ∑ j, (p v).mass j *
        ((if (p v).formal j then coldRead181 D e L (p v).S (pad w + (p v).u j)
          else coldRead181 D e L T (w + (p v).u j ∘ some)) - C)) := by
  let G := buildFamily D.r ν
  let J := buildFamily D.r (Option ν)
  have hG : IsGauss (planar (fromLibrary D.cold.toPrice) (trivAV_ultra Qbar)) G :=
    isGauss_build D.r ν
  have hJ : IsGauss (planar (fromLibrary D.cold.toPrice) (trivAV_ultra Qbar)) J :=
    isGauss_build D.r (Option ν)
  choose R hR _ using fun u : FinPlace ℚ => measurable_local ν u t ht
  have hc : OneCut G J (liftLaws D.law) ht R :=
    one_cut D.image D.dom D.budget ht hR hG (Other.assemble (one_variable hG hJ))
  let W := MvPolynomial.map e ∘ T
  let f := Torus.polyLoss G R L W w
  let B := ∑ v : InfinitePlace F, (Place.inf v).weight * Other.amount e G J L T w (p v) t
  obtain ⟨hf,hnn,hs,hl,_⟩ := hc e L T hn hi w p hp
  have hcon : Rear.Conclusion (e.comp i) (liftLaws D.law) ht f B :=
    Rear.conclude D.marg (e.comp i) f hf hnn fun A =>
      (hs.sum_le_tsum A (fun u _ => integral_nonneg_of_ae (hnn u))).trans hl
  have hbound := ConeBridge.selected_bound (H := Torus.polyValue G L W w)
    (P := fun u q => Torus.polyValue (R u q) L W w) D.marg hcon U V
  have hv {α : Type} [Finite α] (S : X → MvPolynomial α F) (x : α → ℝ) :
      coldRead181 D e L S x = Torus.polyValue (buildFamily D.r α) L (MvPolynomial.map e ∘ S) x :=
    pairValue181 D.r (isGauss_build D.r α) L (MvPolynomial.map e ∘ S) x
  dsimp only
  simp only [hv]
  refine le_trans (le_of_eq ?_) hbound
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
  exact congrArg (fun x => z.val.place.weight * (Torus.polyValue G L W w - x))
    (pairRead181 (D.warm (e.comp i) u z ht) (hR u) L W w)

omit [NumberField F] [Fintype X] in
/-- Reading a tensor with coefficients in F uses the unchanged arena
variables and the selected base-field samples. -/
theorem fieldEval209 (D : PairData181) (i : K →+* F) (e : F →+* Qbar)
    (S : X → MvPolynomial ν F) (w : ν → ℝ) :
    (system196 D i e).arena.eval w ∘ S =
      D.r.arena.eval w ∘ MvPolynomial.map e ∘ S := by
  change (restrict196 D.r.arena e).eval w ∘ S = _
  rw [evalRestrict196]
  rfl

omit [NumberField F] in
theorem fieldCold209 (D : PairData181) (i : K →+* F) (e : F →+* Qbar)
    (L : Layout Plane X) (S : X → MvPolynomial ν F) (w : ν → ℝ) :
    (system196 D i e).cold.price.real L ((system196 D i e).arena.eval w ∘ S) =
      coldRead181 D e L S w := by
  rw [fieldEval209]
  rfl

omit [NumberField F] in
theorem fieldWarm209 (D : PairData181) (i : K →+* F) (e : F →+* Qbar)
    (L : Layout Plane X) (S : X → MvPolynomial ν F) (w : ν → ℝ)
    (v : FinPlace K) {t : ℝ} (ht : 0 < t) :
    (system196 D i e).mean v t (fun y =>
      ((system196 D i e).lab y).price.real L ((system196 D i e).arena.eval w ∘ S)) =
      (D.warm (e.comp i) (base196 v) (point196 v) ht).mean (fun y =>
        ((D.warm (e.comp i) (base196 v) (point196 v) ht).box.lab y).price.real L
          (D.r.arena.eval w ∘ MvPolynomial.map e ∘ S)) := by
  rw [fieldEval209]
  let g (r : {z : ℝ // 0 < z}) :=
    let B := D.warm (e.comp i) (base196 v) (point196 v) r.property
    B.mean fun y => (B.box.lab y).price.real L
      (D.r.arena.eval w ∘ MvPolynomial.map e ∘ S)
  exact congrArg g (show (⟨safe196 t,safePos196 t⟩ : {z : ℝ // 0 < z}) = ⟨t,ht⟩
    from Subtype.ext (show safe196 t = t from ite_eq_left ht))

/-- The two-state comparison with a coefficient extension. The finite
charges stay on K. The deformation and its infinite-place estimates
are taken over F. Only the original tensor must be integral. -/
theorem fieldRaw209 (D : PairData181) (i : K →+* F) (e : F →+* Qbar)
    (L : Layout Plane X)
    (S : X → MvPolynomial ν F) (hn : S ≠ 0)
    (hi : ∀ x d, IsIntegral ℤ ((S x).coeff d))
    (T : InfinitePlace F → X → MvPolynomial (Option ν) F)
    (he : ∀ v, atOne (T v) = S)
    {κ b ε : ℝ} (hk : 0 < κ) (hb : 0 < b) (hε : 0 < ε)
    (w f : ν → ℝ) (s : InfinitePlace F → ν → ℝ) (M H : InfinitePlace F → ℝ)
    (harch : ∀ (v : InfinitePlace F) (z : Option ν → ℂ),
      (∀ j, ‖z j‖ = Real.exp (j.elim (-M v) (fun l => s v l - b * f l))) →
      Real.sqrt (∑ x, ‖MvPolynomial.eval₂ v.embedding z (T v x)‖ ^ 2) ≤ Real.exp (H v))
    (V : Finset (FinPlace K)) :
    let P := system196 D i e
    let C := P.cold.price.real L (P.arena.eval w ∘ S)
    (∑ v ∈ V, v.place.weight *
      (C - P.mean v (κ/b) (fun y =>
        (P.lab y).price.real L (P.arena.eval w ∘ S)))) ≤
      ∑ v : InfinitePlace F, (Place.inf v).weight *
        ((κ/b) * H v + (P.cold.price.real L
          (P.arena.eval (pad w + fun o => (κ/b) * o.elim (-M v) (s v)) ∘
            T v) - C) +
         (κ/ε) * (P.cold.price.real L
           (P.arena.eval (w + (-ε) • f) ∘ S) - C)) := by
  let h := div_pos hk hb
  let g (u : FinPlace ℚ) (z : PPlace K u.resPrime.val) :=
    z.val.place.weight * (coldRead181 D e L S w -
      (D.warm (e.comp i) u z h).mean (fun y =>
        ((D.warm (e.comp i) u z h).box.lab y).price.real L
          (D.r.arena.eval w ∘ MvPolynomial.map e ∘ S)))
  have hs := sum196 V g
  let p (v : InfinitePlace F) : Present F X ν :=
    { S := T v
      idx := Bool
      formal := id
      u := fun d => if d then fun o => (κ/b) * o.elim (-M v) (s v) else (-ε) • pad f
      mass := fun d => if d then 1 else κ/ε
      M := H v
      shift_zero := by intro d hd; cases d <;> simp_all [pad]
      nonneg := by intro d; cases d <;> simp [div_nonneg hk.le hε.le] }
  have ha (v : InfinitePlace F) : admissible S (κ/b) v (p v) := by
    refine ⟨he v,fun z hz => harch v z ?_⟩
    have hr : (κ/b)⁻¹ • ∑ a, (p v).mass a • (p v).u a =
        fun o : Option ν => o.elim (-M v) (fun l => s v l - b * f l) := by
      dsimp only [p]
      rw [Fintype.sum_bool]
      funext o
      cases o <;> simp [pad] <;> field_simp
      ring
    rw [hr] at hz
    exact hz
  have hp := fieldBound209 D h i e L S hn hi w p ha
    (V.image base196) (fun u => Finset.univ.filter (fun z : PPlace K u.resPrime.val => z.val ∈ V))
  dsimp only
  simp only [fieldCold209]
  refine le_trans (le_of_eq ?_) (le_trans (le_of_eq hs) (le_trans hp (le_of_eq ?_)))
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [fieldWarm209 D i e L S w v h]
    rfl
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only [p]
  erw [Fintype.sum_bool]
  simp only [id_eq,Bool.false_eq_true,↓reduceIte,one_mul]
  rw [← add_assoc]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fieldBound209
#print axioms Erdos366.Skeleton.Neutral.fieldEval209
#print axioms Erdos366.Skeleton.Neutral.fieldCold209
#print axioms Erdos366.Skeleton.Neutral.fieldWarm209
#print axioms Erdos366.Skeleton.Neutral.fieldRaw209
