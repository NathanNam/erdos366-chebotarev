import SK413Gap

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


open Erdos366.Prices.Cut
open Gauss PowerPrice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K X J I F B : Type} [Field K] [Field B] [Field F] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J I N)
local notation "ν[" b "]" => Var (P.Assign b) P.Term
set_option maxHeartbeats 5500000

variable [Fintype I]


theorem reserve413 (κ M δ : ℝ) (C : I → ℝ) (R : I → Fin (N+1) → ℝ) (T : Fin N → ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ b : ℝ, 0 < b → ∀ α ε : ℝ,
    let w := modeW291 P b true (sensorW210 P H b α ε)
    let ρ := pad w + (fun o : Option ν[b] => (κ/b) * o.elim (-M) (shift384 P b C R T))
    ∀ (v : AbsoluteValue B ℝ) (σ : F →+* B) (z : Option ν[b] → B),
      (∀ o, v (z o) = Real.exp (-ρ o)) →
      let φ := ev331 (noise298 P b) σ z
      let e := edge333 P b (ins331 (F:=F) (noise298 P b))
      let D : aux342 P b F := MvPolynomial.X (Sum.inl none)
      ∀ (i : I) (j : Fin (N+1)),
        φ (e i j) ≠ 0 ∧ max 1 (v (φ D))*v (φ (e i j))*Real.exp (δ/b)^11 < 1 := by
  filter_upwards [gap413 P κ M δ C R T] with H hH
  intro b hb α ε w ρ v σ z hz φ e D i j
  have he : v (φ (e i j)) = Real.exp (-ρ (some (pulse290 P b i j))) :=
    (congrArg v (pulseEval396 P b σ z i j)).trans (hz _)
  have hD : φ D = z none := by
    unfold φ ev331 D
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  constructor
  · intro h
    rw [h,map_zero] at he
    exact (Real.exp_pos _).ne he
  · have hd : v (φ D) = Real.exp (-((κ/b)*(-M))) := by
      rw [hD,hz]
      change Real.exp (-(0+(κ/b)*(-M))) = _
      rw [zero_add]
    rw [hd,he]
    exact exponent413 κ M δ b _ hb (hH b hb α ε i j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reserve413
