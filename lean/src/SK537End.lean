import SK536End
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
variable [CharZero F] [IsAlgClosed F] (ι : K →+* F) (H : ℝ)
local notation "Y₀" => P.rig ι 1 H true b
local notation "Y₁" => Mux.rig S₀ ι 1 H true b
variable {B : Type} [Field B] (σ : F →+* B)

def line537 (n : ℕ) (V : ∀ k, Mux.Assign (sub521 P k) b →
    Data382 (aux342 (sub521 P k) b F) N) (i : Fin 2 × I) (x : P.Assign b) : V₀ :=
  line382 (pair516 P b Y₀ f₀ n D₀ x i.2
    (data525 P i.2 b (V i.2 (project521 P i.2 b x)))) i.1

theorem read537 (z : Option (Var (P.Assign b) P.Term) → B)
    (n : ℕ) (V : ∀ k, Mux.Assign (sub521 P k) b →
    Data382 (aux342 (sub521 P k) b F) N) (i : Fin 2) (x : P.Assign b) :
    ev331 U₀ σ z (line537 P b ι H n V (i,k) x) =
    ev331 U₁ σ (z ∘ Option.map (slot522 P k b))
      (output417 S₀ b Y₁ n (V k) i (project521 P k b x)) := by
  unfold line537
  rw [pair525]
  rw [← eval523]
  fin_cases i <;> rfl

omit [Fintype X] in
theorem signal537 (y : ∀ k i, Mux.Term (sub521 P k) i → B)
    (i : Fin 2) (x : P.Assign b) :
    (Y₀).signal σ (fun d => y d.2 d.1) (i,k) x =
      (Y₁).signal σ (y k) i (project521 P k b x) := by
  unfold Rig.signal
  refine Finset.sum_congr rfl fun t _ => ?_
  rcases t with ⟨j,_|a⟩ <;> rfl

omit [Fintype I] [Fintype X] [Fintype J] in
theorem slot537 (i : Fin 2) (j : Fin N) (x : P.Assign b) :
    slot536 P b (partner536 (i,k)) j x =
    slot430 S₀ b (partner431 i) j (project521 P k b x) := rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.line537
#print axioms Erdos366.Skeleton.Neutral.read537
#print axioms Erdos366.Skeleton.Neutral.signal537
#print axioms Erdos366.Skeleton.Neutral.slot537
