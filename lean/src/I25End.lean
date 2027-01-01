import I25Source

namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]
variable {a : Arena A B} {p : PriceAt B} {v : AbsoluteValue A ℝ}

/-- The values at every weight on the rational function field itself. -/
structure Family (J A : Type) [Field A] where
  av : (J → ℝ) → AbsoluteValue (RatFunField J A) ℝ
  price : ∀ w, PlanePrice (av w)

variable {J : Type}

def IsGauss (Q : PlanePrice v) (F : Family J A) : Prop :=
  (∀ (w : J → ℝ) (P : MvPolynomial J A),
    F.av w (insertPoly P) = gauss v w P) ∧
  (∀ (w : J → ℝ) (P D : MvPolynomial J A), D ≠ 0 →
    F.av w (insertPoly P / insertPoly D) = gauss v w P / gauss v w D) ∧
  (∀ (w : J → ℝ) {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
    (F.price w).val L (insertPoly ∘ (MvPolynomial.C ∘ T)) = Q.val L T) ∧
  (∀ (w : J → ℝ) {ν X : Type} [Finite ν] [Finite X] (f : ν ↪ J)
    {L : Layout Plane X} {s : Finset Plane}, s.Nonempty → L.supp ⊆ s →
    ∀ (P : X → MvPolynomial ν A) (hP : P ≠ 0) (D : ℕ),
    (∀ x, (P x).totalDegree ≤ D) → ∀ n : ℕ, 0 < n →
    |(F.price w).real L (insertPoly ∘ (MvPolynomial.rename f ∘ P)) -
       approx Q L P hP (w ∘ f) n| ≤
      circleWidth s / n * Real.log (Nat.choose (n * D + Nat.card ν) (Nat.card ν))) ∧
  (∀ (w : J → ℝ) {X : Type} [Finite X] (L : Layout Plane X)
    (P : X → MvPolynomial J A) (hP : P ≠ 0),
    Tendsto (approx Q L P hP w) atTop (𝓝 ((F.price w).real L (insertPoly ∘ P)))) ∧
  (∀ {S X : Type} [Finite X] (L : Layout S X) (P : X → MvPolynomial J A),
    P ≠ 0 → ConvexOn ℝ Set.univ (fun z : (S → Plane) × (J → ℝ) =>
      (F.price z.2).real (L.map z.1) (insertPoly ∘ P)))

def buildFamily {Q : PlanePrice v} (r : Lifted Q) (J : Type) : Family J A :=
  ⟨fun w => (whole r w).av,fun w => (whole r w).price⟩

theorem isGauss_build {Q : PlanePrice v} (r : Lifted Q) (J : Type) :
    IsGauss Q (buildFamily r J) :=
  ⟨whole_abs r,fun w P D _ => whole_fraction r w P D,
    fun w {_} _ L T => whole_constant_val r w L T,
    fun w {_ _} _ _ f {_ _} hs hL _ hP _ hD _ hn => whole_estimate r w f hs hL hP hD hn,
    fun w {_} _ L P hP => whole_limit r w L P hP,
    fun {_ _} _ L P hP => whole_joint r L P hP⟩

/-- Prices, Proposition 2.5 (1087–1109). One simultaneous choice
for both sorts of input of the proposition. The last clause tests
measurability on every family of original price coordinates. -/
theorem proposition_2_5 (J : Type) :
    ∃ F : Source (AlgebraicClosure ℚ) → Family J (AlgebraicClosure ℚ),
      (∀ b, IsGauss (original b) (F b)) ∧
      ∀ {ι : Type*} [MeasurableSpace ι] (b : ι → Source (AlgebraicClosure ℚ)),
      (∀ {Y : Type} [Finite Y] (M : Layout Plane Y) (U : Y → AlgebraicClosure ℚ),
        Measurable (fun i => (original (b i)).real M U)) →
      ∀ (w : J → ℝ) {X : Type} [Finite X] (L : Layout Plane X)
        (T : X → RatFunField J (AlgebraicClosure ℚ)),
        Measurable (fun i => ((F (b i)).price w).real L T) := by
  let r (b : Source (AlgebraicClosure ℚ)) := (source_lift b).some
  exact ⟨fun b => buildFamily (r b) J, fun b => isGauss_build (r b) J,
    fun {_} _ b hm w {_} _ L T =>
      whole_measurable (fun i => original (b i)) (fun i => r (b i)) hm w L T⟩

open Erdos366.Prices.Laws

/-- An arbitrary local functional from the circle-width interface
gives an input, keeping every tensor evaluation definitionally. -/
def local_input [CharZero A] [Algebra.IsAlgebraic ℚ A]
    (u : FinPlace ℚ) (t : ℝ) (ht : 0 < t)
    (a : AbsoluteValue A ℝ) (ha : IsNonarchimedean a) (he : ∀ x : ℚ, a x = u.abv x)
    (hv : IsNonarchimedean v) (hp : ∀ x, v x = a x ^ t)
    (P : Functional circleWidth v) : Source A :=
  .localPrice u t ht ⟨a,ha,he,v,hp,planar P hv⟩

def output (F : Family J A) (w : J → ℝ) :
    Functional circleWidth (F.av w) := fromLibrary (F.price w)

theorem output_value (F : Family J A) (w : J → ℝ)
    (L : Layout Plane X) (T : X → RatFunField J A) :
    (output F w).val L T = (F.price w).val L T := rfl

/-- At a prime and scale, measurability on the original pair space
with its pointwise Borel structure, for every tensor of fractions. -/
theorem measurable_local (J : Type) (u : FinPlace ℚ) (t : ℝ) (ht : 0 < t) :
    ∃ F : LocalPair (AlgebraicClosure ℚ) u t → Family J (AlgebraicClosure ℚ),
      (∀ q, IsGauss q.price (F q)) ∧
      ∀ (w : J → ℝ) {X : Type} [Finite X] (L : Layout Plane X)
        (T : X → RatFunField J (AlgebraicClosure ℚ)),
        Measurable (fun q => ((F q).price w).real L T) := by
  obtain ⟨F,hf,hm⟩ := proposition_2_5.{1} J
  exact ⟨fun q => F (.localPrice u t ht q),fun q => hf (.localPrice u t ht q),
    hm (fun q => .localPrice u t ht q) (fun {_} _ L T => (price_cont L T).measurable)⟩

/-- The geometric case with the very same law and geometric functional
as in the simultaneous comparison. -/
theorem geometric_family (J : Type) :
    ∃ (G : Functional circleWidth (trivAV (AlgebraicClosure ℚ)))
      (ρ : PairLaws (AlgebraicClosure ℚ)) (F : Family J (AlgebraicClosure ℚ)),
      Geometric G ∧ Marginals ρ ∧ ImageLaws ρ ∧ ScaleRule (AlgebraicClosure ℚ) ∧
      Laws.Dominates G ρ ∧ Budget G ρ ∧ IsGauss (planar G (trivAV_ultra _)) F := by
  obtain ⟨G,ρ,hg,hm,hi,hr,hd,hb⟩ := theorem_1_3
  obtain ⟨F,hf,_⟩ := proposition_2_5.{0} J
  exact ⟨G,ρ,F (.geometric G ρ hi hd hb),hg,hm,hi,hr,hd,hb,hf _⟩

end
end Erdos366.Prices.Interp
