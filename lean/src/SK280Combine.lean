import SK280Body
import SK280Pay
import SK257End
import SK279End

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


open PowerPrice Finset Erdos366.Prices.Cut
open scoped BigOperators
variable {K X J I : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I] [DecidableEq I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
variable (d : PairData181)
local notation "U₀" => system196 d ι₀ (embedding196 K)

/-- Assemble a single field, twist and cold body at the chosen scale.
The embedding average charges each constant exactly once. -/
theorem combine280 (T r α ε κ M : ℝ) (v : ∀ i, P.Term i → ℝ)
    (D : ℕ) (p : ℚ) (H : (K →+* ℂ) → ℝ)
    (hε : 0 ≤ ε) (hr : 0 < r)
    (hH : ∀ τ σ : K →+* ℂ, (∀ x, ‖τ x‖ = ‖σ x‖) → H τ = H σ)
    (hpay : ∀ {r : ℝ}, 0 < r → ∀ (α ε : ℝ), 0 ≤ ε →
      ∀ (F : IntermediateField K Ω) [Algebra ℚ F] (R : Rig F (P.Assign r) P.Term),
        extend197 F.val.toRingHom R.trial = (P.rig ι₀ 1 T true r).trial →
        let U := system196 d (algebraMap K F) ((embedding196 K).comp F.val.toRingHom)
        let s := PowerPrice.extend (P.Assign r) v 0
        let w := pad (sensorW210 P T r α ε) + fun o : Option ν[r] => (κ/r)*o.elim (-M) s
        let A := powerCostBody280 U R w
        (∀ (a : ∀ k, P.Term (0,k)) (b : ∀ k, P.Term (1,k)) (c : I → F) (D : ℕ),
          (deform197 R.trial (wire250 (S:=Fin 2 × I) R D (sheet279 a b c))).mapCoeff
            (U.arena.eval w) ∈ A.lower) ∧
        (Body.view U.cold.lab R.trial.tap + A).cost R.trial.env ≤
          (P.rig ι₀ 1 T true r).cold U₀ (wt (numerator280 P T κ v) r))
    (hArch : letI := Fintype.ofFinite (P.Assign r)
      ∀ (F : IntermediateField K Ω) [FiniteDimensional K F] [Algebra ℚ F]
        (R : Rig F (P.Assign r) P.Term),
        (∀ i k x, F.val.toRingHom (R.coeff i k x) = (P.rig ι₀ 1 T true r).coeff i k x) →
        ∀ (σ : F →+* ℂ) (z : Option ν[r] → ℂ),
          (∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l =>
            PowerPrice.extend (P.Assign r) v 0 l - r*sensorF210 P r α l))) →
          ∃ g : (ν[r] → Bool) → P.Assign r → ℝ,
            (∀ e x, 0 ≤ g e x + 0) ∧ (𝔼 e, 𝔼 x, g e x) ≤ H (σ.comp (algebraMap K F)) ∧
            ∀ e x, (∑ᶠ k, ‖MvPolynomial.eval₂Hom σ (twist279 σ z e)
              (wire250 R D (sheet279 (fun _ => (0,none)) (fun _ => (0,none)) (fun _ => (p:F))) x k)‖^2) ≤ Real.exp (2*g e x)) :
    deformation210 P d T r α ε κ
      ((𝔼 φ, κ/r * H φ) + ((P.rig ι₀ 1 T true r).cold U₀ (wt (numerator280 P T κ v) r)
        - (P.rig ι₀ 1 T true r).cold U₀ (wt (P.score 1 T 0 0) r))) := by
  let := Fintype.ofFinite (P.Assign r)
  obtain ⟨F,hF,_,R,he,ht,hone⟩ := field250 P T r ∅
  let : FiniteDimensional K F := hF
  let nf : NumberField F := NumberField.of_module_finite K F
  let i := algebraMap K F
  let j := F.val.toRingHom
  let U := system196 d i ((embedding196 K).comp j)
  let s := PowerPrice.extend (P.Assign r) v 0
  let w := pad (sensorW210 P T r α ε) + fun o : Option ν[r] => (κ/r)*o.elim (-M) s
  let B := powerCostBody280 U R w
  have hij : j.comp i = ι₀ := rfl
  obtain ⟨hmem,hcost⟩ := hpay hr α ε hε F R ht
  refine ⟨F,inferInstance,nf,i,j,hij,ν[r] → Bool,inferInstance,inferInstance,
    sign226 F,root226,R.trial,ht,fun _ => wire250 R D (sheet279 (fun _ => (0,none)) (fun _ => (0,none)) (fun _ => (p:F))),
    fun _ => s,fun _ => M,fun u => H (u.embedding.comp i),0,fun _ => B,
    fun _ => hone D _,fun _ => hmem _ _ _ _,?_,?_⟩
  · intro u z hz
    exact hArch F R he u.embedding z hz
  · rw [← places257 i (fun φ => κ/r * H φ)
      (fun τ σ h => congrArg (κ/r * ·) (hH τ σ h))]
    refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (Place.inf u).weight_pos.le
    exact add_le_add le_rfl (sub_le_sub hcost le_rfl)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.combine280
