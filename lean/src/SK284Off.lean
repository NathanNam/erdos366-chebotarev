import SK280End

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

/-- Split the explicit majorant after joint estimation. The same X is
used throughout, so no independence of samples is required. -/
theorem poolOff284 {X Λ I : Type} [Fintype X] [Fintype Λ] [Fintype I]
    (B : ℕ) (f : I → X → ℝ) (g : Λ → X → ℝ) (Q : X → I → ℝ)
    (hm : (𝔼 e, 𝔼 x, g e x) ≤ (B:ℝ)/2 * (𝔼 x, ∑ k, Q x k) +
      (Fintype.card (Fin 2 × I) : ℝ)*(1+Real.log (Nat.card X)))
    (hf : ∀ x k, Q x k/2 ≤ f k x) :
    (𝔼 e, 𝔼 x, g e x) ≤ ∑ k, limit254 B (f k) := by
  apply hm.trans
  have hc : (Fintype.card (Fin 2 × I):ℝ) * (1+Real.log (Nat.card X)) =
      ∑ _k : I, 2 * (1+Real.log (Nat.card X)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,
      sum_const,card_univ,nsmul_eq_mul]
    ring
  rw [expect_sum_comm,mul_sum,hc,← sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => add_le_add_left ?_ _
  rw [div_mul_eq_mul_div,mul_div_assoc,expect_div]
  exact mul_le_mul_of_nonneg_left (expect_le_expect fun x _ => hf x k) (by positivity)

open PowerPrice Finset
open scoped Matrix.Norms.L2Operator BigOperators
variable {K X J I : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I] [DecidableEq I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω


/-- With the off-diagonal coefficient set to zero, each side contributes
its own second moment without any conjugacy assumption. -/
def offSample284 (k : I) (q t m n y : ℝ) (φ : K →+* ℂ) (x : X) : ℝ :=
  (m/y^2*(‖φ ((P.win (0,k)).x x : K)‖^2+1)+q+
    (n/y^2*(‖φ ((P.win (1,k)).x x : K)‖^2+1)+t))/2

def offBound284 (q t m n y : ℝ) (D : ℕ) (φ : K →+* ℂ) : ℝ :=
  let := Fintype.ofFinite (P.Assign D)
  ∑ k : I, limit254 D (fun x : P.Assign D => offSample284 P k q t m n y φ (x.1 (P.page (0,k) 0)))

omit [DecidableEq I] [Nonempty X] [NumberField K] in
theorem offInvariant284 (q t m n y : ℝ) (D : ℕ)
    (τ σ : K →+* ℂ) (h : ∀ x, ‖τ x‖ = ‖σ x‖) :
    offBound284 P q t m n y D τ = offBound284 P q t m n y D σ := by
  simp only [offBound284,offSample284,h]

/-- A simultaneous majorant for an uncoupled batch at any disk radius. -/
theorem majorOff284 (α M : ℝ)
    (hi : ∀ k : I, (P.win (0,k)).d = 1) (hj : ∀ k : I, (P.win (1,k)).d = 1)
    (hpi : ∀ k : I, Fintype.card (P.Piece (0,k)) = 1)
    (hpj : ∀ k : I, Fintype.card (P.Piece (1,k)) = 1)
    (hp : ∀ k : I, P.page (0,k) 0 = P.page (1,k) 0)
    {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y) :
    ∀ (T : ℝ) (D : ℕ), 0 < D →
      let r := (D:ℝ)
      letI := Fintype.ofFinite (P.Assign r)
      let s := PowerPrice.extend (P.Assign r) (shift280 P α (m/y^2) (n/y^2) q t) 0
      ∀ (F : IntermediateField K Ω) [FiniteDimensional K F] [Algebra ℚ F]
        (R : Rig F (P.Assign r) P.Term),
        (∀ i k x, F.val.toRingHom (R.coeff i k x) = (P.rig ι₀ 1 T true r).coeff i k x) →
        ∀ (σ : F →+* ℂ) (z : Option ν[r] → ℂ),
          (∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l => s l - r*sensorF210 P r α l))) →
          ∃ g : (ν[r] → Bool) → P.Assign r → ℝ,
            (∀ e x, 0 ≤ g e x + 0) ∧
            (𝔼 e, 𝔼 x, g e x) ≤ offBound284 P q t m n y D (σ.comp (algebraMap K F)) ∧
            ∀ e x, (∑ᶠ k, ‖MvPolynomial.eval₂Hom σ (twist279 σ z e)
              (wire250 R D (sheet279 (fun _ => (0,none)) (fun _ => (0,none)) (fun _ => (0:F))) x k)‖^2) ≤ Real.exp (2*g e x) := by
  intro T D hD r s F hF alg R he σ z hz
  let := Fintype.ofFinite (P.Assign r)
  have hr : 0 < r := Nat.cast_pos.mpr hD
  have hy' := zero_lt_one.trans_le hy
  let C := fun i => -(Real.log (r*(P.weight i * Real.exp (-2*α))/D))/2
  have hs := slot280 P hD α M (div_pos hm (pow_pos hy' 2))
    (div_pos hn (pow_pos hy' 2)) hq ht z hz
  obtain ⟨τ,hτ⟩ := extend254 F σ
  rw [← hτ]
  have hcenter (k : I) :
      center279 (fun _ => (0,none)) (fun _ => (0,none)) (fun _ => (0:F))
        C (τ.comp F.val.toRingHom) z k = 0 := by
    simp [center279]
  obtain ⟨g,hg,hm',hg'⟩ := joint279 P hr R D hD
    (fun _ => (0,none)) (fun _ => (0,none)) (fun _ => (0:F))
    α (τ.comp F.val.toRingHom) z s M (fun _ _ => rfl) hz
    (fun k => by rw [hcenter k, norm_zero]; exact zero_lt_one)
  let φ := (τ.comp F.val.toRingHom).comp (algebraMap K F)
  let f := fun (k : I) (x : P.Assign r) => offSample284 P k q t m n y φ (x.1 (P.page (0,k) 0))
  refine ⟨g,hg,poolOff284 D f g _ hm' ?_,hg'⟩
  intro x k
  obtain ⟨hU,hV,hU',hV'⟩ := hs k
  have h₁ := descend280 P F R he C τ z x (0,k)
  have h₂ := descend280 P F R he C τ z x (1,k)
  simp only [value279]
  rw [hcenter k]
  simp only [star_zero, zero_mul, Complex.zero_re, mul_zero, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, div_one]
  rw [h₁,h₂,
    diagonal244 P τ r (0,k) _ x (hi k) (hpi k) (hU none) (fun l => hU (some l)) hU',
    diagonal244 P τ r (1,k) _ x (hj k) (hpj k) (hV none) (fun l => hV (some l)) hV',
    ← hp k]
  exact le_of_eq rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.poolOff284
#print axioms Erdos366.Skeleton.Neutral.offSample284
#print axioms Erdos366.Skeleton.Neutral.offBound284
#print axioms Erdos366.Skeleton.Neutral.offInvariant284
#print axioms Erdos366.Skeleton.Neutral.majorOff284
