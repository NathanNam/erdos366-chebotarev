import SK464End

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


open Gauss PowerPrice Finset WindowPrice
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
    (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
set_option maxHeartbeats 8900000

variable [CharZero F] [IsAlgClosed F] (ι : K →+* F) (W : Frame442 F N)
    {α M : ℝ} {C : Fin 2 → ℝ} {R : Fin 2 → Fin (N+1) → ℝ} {T : Fin N → ℝ}
    {r : ℝ}
set_option maxHeartbeats 17000000
set_option maxRecDepth 24000

variable {m : ℕ} (w : F) (i k : Fin 2) (p : Fin N → Fin (2*(m+1)))
  [Fintype J] (H : ℝ)
local notation "Z₀" => spin453 P b w i k p τ z
local notation "σ₀" => ev331 U₀ τ Z₀
local notation "l₀" => local333 P b (P.rig ι 1 H true b) f₀
local notation "e₀" => edge333 P b f₀
open scoped ComplexConjugate

open Erdos366.Hermite OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped BigOperators Matrix.Norms.L2Operator
variable [NumberField K] [IsGalois ℚ K] [Fintype X] [Nonempty X] (φ : K →+* ℂ)
local notation "Y₀" => recode290 (Rig.trial (P.rig ι 1 H true b)) (route290 P b)
local notation "L₀" => packet444 P b (mirror446 ι φ) W
local notation "D₀" => (MvPolynomial.X (Sum.inl none) : V₀)
local notation "Path₀" => Fin N → Fin (2*(m+1))
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000

abbrev cycle466 (m N : ℕ) := Fin 2 × Fin 2 × (Fin N → Fin (2*(m+1)))

theorem commute466 {U : Type} [Fintype U] (g : cycle466 m N → U → ℝ) (h : U → ℝ)
    (he : ∀ x, (𝔼 i, 𝔼 k, 𝔼 p, g (i,k,p) x) ≤ h x) :
    (𝔼 j, 𝔼 x, g j x) ≤ 𝔼 x, h x := by
  rw [expect_comm]
  refine expect_le_expect fun x _ => ?_
  have eq₁ : (𝔼 j, g j x) = 𝔼 i, 𝔼 t, g (i,t) x :=
    expect_product univ univ (fun j => g j x)
  rw [eq₁]
  refine le_trans ?_ (he x)
  exact le_of_eq (expect_congr rfl fun i _ =>
    expect_product univ univ (fun t => g (i,t) x))

def phases466 (j : cycle466 m N) : ν₀ → F := phase452 P b w j.1 j.2.1 j.2.2

omit [NumberField K] [IsGalois ℚ K] [Fintype X] [Nonempty X] [Fintype J]
  [CharZero F] [IsAlgClosed F] in
theorem legal466 (hw : w^(2*(m+1)) = 1) (j : cycle466 m N) :
    phases209 (phases466 P b w j) := torsion452 P b w _ _ _ hw

theorem cap466 (n B : ℕ) (hB : 0 < B) (hb : 0 < b) (x₀ : P.Assign b)
    (Q : P.Assign b → (Fin 2 → Fin (Nat.card (P.Assign b))) → V₀)
    (hq : witness463 P b ι W H φ n B x₀ Q)
    (hw : w^(2*(m+1)) = 1)
    (hv : InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι))
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J) (hd : ∀ s, (P.win s).d = 1)
    (hr : r < 1) (h : sizes458 τ W R T r) (hW : reality459 τ W)
    (hz : shell455 P b z α M C R T)
    (hC : C = fun i => -(Real.log (b*(P.weight i * Real.exp (-2*α))/B))/2)
    {ε δ : ℝ} (hg : ∀ x, good450 m n (z none) (τ w) ε δ
      (tail455 P b τ z x 0 W.r) (tail455 P b τ z x 1 W.s)
      (List.ofFn (rows458 P b τ z ι W hr h hz x))) :
    letI := Fintype.ofFinite (P.Assign b)
    ∃ g : cycle466 m N → P.Assign b → ℝ,
      (∀ j x, 0 ≤ g j x) ∧
      (𝔼 j, 𝔼 x, g j x) ≤
        (B:ℝ) * ((1+ε) * (𝔼 x, bound464 P b τ ι W x) + δ) +
          (Fintype.card (Fin 2) : ℝ)*(1+Real.log (Nat.card (P.Assign b))) ∧
      ∀ j x, (∑ᶠ l, ‖original300 Y₀ U₀ Q τ
        (fun o => τ (lift209 (phases466 P b w j) o) * z o) x l‖^2) ≤ Real.exp (2*g j x) := by
  let := Fintype.ofFinite (P.Assign b)
  let g := fun (j : cycle466 m N) x => cost463 P b τ z ι W w j.1 j.2.1 j.2.2 H φ n B x
  have hq' (j : cycle466 m N) (x : P.Assign b) :=
    point463 P b τ z ι W w j.1 j.2.1 j.2.2 H φ n B hB hb x₀ x Q hq hw hv hp hd hr h hW hz hC (hg x)
  refine ⟨g,fun j x => (hq' j x).1,?_,fun j x => (hq' j x).2⟩
  have hle := commute466 g _ (fun x =>
    (cost464 (m:=m) P b τ z ι W w H φ n B hB x hw hv hp hd hr h hW hz (hg x)).le)
  simp only [expect_add_distrib,Fintype.expect_const,← mul_expect] at hle
  exact hle


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cycle466
#print axioms Erdos366.Skeleton.Neutral.commute466
#print axioms Erdos366.Skeleton.Neutral.phases466
#print axioms Erdos366.Skeleton.Neutral.legal466
#print axioms Erdos366.Skeleton.Neutral.cap466
