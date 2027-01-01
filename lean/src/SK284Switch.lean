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

/-- Pay for one polynomial per infinite place in the original deformation.
Only the common field, trial, scale and phase distribution are fixed. -/
theorem switch284 (α κ M : ℝ) (v : (K →+* ℂ) → ∀ i, P.Term i → ℝ)
    (p : (K →+* ℂ) → I → ℚ) (H : ℕ → (K →+* ℂ) → ℝ)
    (hv : ∀ τ σ : K →+* ℂ, (∀ x, ‖τ x‖ = ‖σ x‖) → v τ = v σ)
    (hH : ∀ D, ∀ τ σ : K →+* ℂ, (∀ x, ‖τ x‖ = ‖σ x‖) → H D τ = H D σ)
    (hArch : ∀ (T : ℝ) (D : ℕ), 0 < D → let r := (D : ℝ)
      letI := Fintype.ofFinite (P.Assign r)
      ∀ (F : IntermediateField K Ω) [FiniteDimensional K F] [Algebra ℚ F]
        (R : Rig F (P.Assign r) P.Term),
        (∀ i k x, F.val.toRingHom (R.coeff i k x) = (P.rig ι₀ 1 T true r).coeff i k x) →
        ∀ (σ : F →+* ℂ) (z : Option ν[r] → ℂ),
          (∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l =>
            PowerPrice.extend (P.Assign r) (v (σ.comp (algebraMap K F))) 0 l - r*sensorF210 P r α l))) →
          ∃ g : (ν[r] → Bool) → P.Assign r → ℝ,
            (∀ e x, 0 ≤ g e x + 0) ∧ (𝔼 e, 𝔼 x, g e x) ≤ H D (σ.comp (algebraMap K F)) ∧
            ∀ e x, (∑ᶠ k, ‖MvPolynomial.eval₂Hom σ (twist279 σ z e)
              (wire250 R D (sheet279 (fun _ => (0,none)) (fun _ => (0,none)) (fun k => (p (σ.comp (algebraMap K F)) k : F))) x k)‖^2) ≤ Real.exp (2*g e x)) :
    ∀ᶠ T : ℝ in atTop, ∀ ε : ℝ, 0 ≤ ε → ∀ D : ℕ, 0 < D →
    deformation210 P d T D α ε κ
      (𝔼 φ, (κ/D * H D φ + ((P.rig ι₀ 1 T true D).cold U₀ (wt (numerator280 P T κ (v φ)) D)
        - (P.rig ι₀ 1 T true D).cold U₀ (wt (P.score 1 T 0 0) D)))) := by
  filter_upwards [eventually_all.mpr (fun φ => payment280 P d κ M (v φ))] with T hT
  intro ε hε D hD
  let r := (D : ℝ)
  have hr : 0 < r := Nat.cast_pos.mpr hD
  let := Fintype.ofFinite (P.Assign r)
  obtain ⟨F,hF,_,R,he,ht,hone⟩ := field250 P T r ∅
  let : FiniteDimensional K F := hF
  let nf : NumberField F := NumberField.of_module_finite K F
  let i := algebraMap K F
  let j := F.val.toRingHom
  let U := system196 d i ((embedding196 K).comp j)
  let s (φ : K →+* ℂ) := PowerPrice.extend (P.Assign r) (v φ) 0
  let w (φ : K →+* ℂ) := pad (sensorW210 P T r α ε) +
    fun o : Option ν[r] => (κ/r)*o.elim (-M) (s φ)
  let B (φ : K →+* ℂ) := powerCostBody280 U R (w φ)
  let φ := fun u : InfinitePlace F => u.embedding.comp i
  have hij : j.comp i = ι₀ := rfl
  refine ⟨F,inferInstance,nf,i,j,hij,ν[r] → Bool,inferInstance,inferInstance,
    sign226 F,root226,R.trial,ht,
    fun u => wire250 R D (sheet279 (fun _ => (0,none)) (fun _ => (0,none))
      (fun k => (p (φ u) k : F))),
    fun u => s (φ u),fun _ => M,fun u => H D (φ u),0,fun u => B (φ u),
    fun _ => hone D _,fun u => (hT (φ u) hr α ε hε F R ht).1 _ _ _ _,?_,?_⟩
  · intro u z hz
    exact hArch T D hD F R he u.embedding z hz
  · let price := fun ψ : K →+* ℂ => κ/(D:ℝ) * H D ψ +
      ((P.rig ι₀ 1 T true D).cold U₀ (wt (numerator280 P T κ (v ψ)) D)
        - (P.rig ι₀ 1 T true D).cold U₀ (wt (P.score 1 T 0 0) D))
    have hinv : ∀ τ σ : K →+* ℂ, (∀ x, ‖τ x‖ = ‖σ x‖) → price τ = price σ := by
      intro τ σ h
      unfold price
      rw [hH D τ σ h,hv τ σ h]
    have ht' := places257 i price hinv 0
    simp only [add_zero] at ht'
    refine le_trans ?_ ht'.le
    refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (Place.inf u).weight_pos.le
    exact add_le_add le_rfl (sub_le_sub (hT (φ u) hr α ε hε F R ht).2 le_rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.switch284
