import SK525End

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


open PowerPrice Finset WindowPrice Gauss Erdos366.Prices.Cut Asymptotic
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J I : Type} [Field K] {A : Env X} {N : ℕ}
  (P : Mux K A J (Fin 2 × I) N) (k : I) (b : ℝ)
variable [Fintype I] [Fintype X] [Fintype J]
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "S₀" => sub521 P k
local notation "ν₁" => Var (Mux.Assign S₀ b) (Mux.Term S₀)
set_option maxHeartbeats 9500000
local notation "U₀" => noise298 P b
local notation "U₁" => noise298 S₀ b
variable {F : Type} [Field F]
local notation "V₀" => aux342 P b F
local notation "V₁" => aux342 S₀ b F
local notation "f₀" => ins331 (F:=F) U₀
local notation "f₁" => ins331 (F:=F) U₁
local notation "σ₀" => lift523 (F:=F) P k b
local notation "ρ" => Units.map (RingHom.toMonoidHom σ₀)
local notation "D₀" => (MvPolynomial.X (Sum.inl none) : V₀)
local notation "D₁" => (MvPolynomial.X (Sum.inl none) : V₁)
variable [CharZero F] [IsAlgClosed F] (ι : K →+* F)
    {B : Type} [Field B] (v : AbsoluteValue B ℝ) (σ : F →+* B)
    (z : Option (Var (P.Assign b) P.Term) → B)
local notation "z₁" => z ∘ Option.map (slot522 P k b)

theorem read533 (H : ℝ) (n : ℕ) (x : P.Assign b)
    (U : Data382 V₁ N) (hU : controls400 S₀ b U)
    (hσ : ∀ a, v (σ a) ≤ 1) (hv : IsNonarchimedean v)
    (hz : ∀ i ∈ U₁, v (z₁ (some i)) = 1) :
    let φ := ev331 U₁ σ z₁
    let e := edge333 S₀ b f₁
    (∀ j, guard393 v (φ D₁) (φ (e 0 j)) (φ (e 1 j))) →
    let u := pair516 P b (P.rig ι 1 H true b) f₀ n D₀ x k (data525 P k b U)
    let ψ := ev331 U₀ σ z
    (∀ i, v (ψ (line382 u i)) ≤ 1) ∧
      v (ψ (diff331 U₀ * u.x)) ≤ 1 := by
  intro φ e hg
  have ho := output400 S₀ b ((S₀).rig ι 1 H true b) n (project521 P k b x)
    U hU v hv σ z₁ hσ hz hg
  have hD : σ₀ (diff331 U₁) = diff331 U₀ := by simp [diff331,lift523]
  rw [pair525]
  constructor
  · intro i
    have he : line382 (map337 σ₀ (pair382 S₀ b ((S₀).rig ι 1 H true b) f₁ n D₁
        (project521 P k b x) U)) i = σ₀ (line382 (pair382 S₀ b ((S₀).rig ι 1 H true b)
          f₁ n D₁ (project521 P k b x) U) i) := by
      fin_cases i <;> rfl
    rw [he,eval523]
    exact ho.1 i
  · have ht := ho.2 0 1
    rw [Matrix.smul_apply,smul_eq_mul] at ht
    change v (ev331 U₀ σ z (diff331 U₀ * σ₀ _)) ≤ 1
    rw [← hD,← map_mul,eval523]
    exact ht

omit [Fintype I] in
theorem block533 [DecidableEq I] {L : Type} [CommRing L]
    (ψ : L →+* B) (D : L) (c : I → L) (h : ∀ k, v (ψ (D * c k)) ≤ 1) :
    ∀ i j, v (ψ ((D • Matrix.blockDiagonal (fun k => matrix382 (c k))) i j)) ≤ 1 := by
  rintro ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.smul_apply,smul_eq_mul]
  by_cases e : k = l
  · subst l
    rw [Matrix.blockDiagonal_apply_eq]
    fin_cases i <;> fin_cases j <;> first | exact h k | simp [matrix382]
  · rw [Matrix.blockDiagonal_apply_ne _ _ _ e]
    simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.read533
#print axioms Erdos366.Skeleton.Neutral.block533
