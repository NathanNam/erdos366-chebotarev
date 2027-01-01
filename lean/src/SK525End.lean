import SK523End
import SK524End
import SK463End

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

def data525 (U : Data382 V₁ N) : Data382 V₀ N where
  c := σ₀ ∘ U.c
  C := σ₀ ∘ U.C
  H := σ₀ ∘ U.H
  B := σ₀ ∘ U.B
  r := ρ ∘ U.r
  s := ρ ∘ U.s
  t := ρ ∘ U.t

theorem raw525 {B : Type} [Field B] (τ : F →+* B) (z : Option ν₀ → B) (w : Raw337 V₁) :
    map337 (ev331 U₀ τ z) (map337 σ₀ w) =
      map337 (ev331 U₁ τ (z ∘ Option.map (slot522 P k b))) w := by
  simp only [map337,eval523]

variable [CharZero F] [IsAlgClosed F] (ι : K →+* F) (H : ℝ)

theorem pair525 (n : ℕ) (x : P.Assign b) (U : Data382 V₁ N) :
    pair516 P b (P.rig ι 1 H true b) f₀ n D₀ x k (data525 P k b U) =
      map337 σ₀ (pair382 S₀ b ((S₀).rig ι 1 H true b) f₁ n D₁ (project521 P k b x) U) := by
  have hd : σ₀ D₁ = D₀ := by simp [lift523]
  have hl (i : Fin 2) :
      σ₀ ∘ local333 S₀ b ((S₀).rig ι 1 H true b) f₁ (project521 P k b x) i =
        local333 P b (P.rig ι 1 H true b) f₀ x (i,k) :=
    funext fun j => local523 P k b ι H x i j
  have he (i : Fin 2) : σ₀ ∘ edge333 S₀ b f₁ i = edge333 P b f₀ (i,k) :=
    funext fun j => edge523 P k b i j
  rw [pair382,final524,hd,hl,hl,he,he]
  rfl

theorem factors525 (n : ℕ) (x : P.Assign b) (U : Data382 V₁ N) :
    pair516 P b (P.rig ι 1 H true b) f₀ n D₀ x k (data525 P k b U) =
      twist337 (σ₀ (edge333 S₀ b f₁ 0 0 * ↑(U.r 0))) (σ₀ (edge333 S₀ b f₁ 1 0 * ↑(U.s 0)))
        (map337 σ₀ (inner460 S₀ b ι H n (project521 P k b x) U)) := by
  rw [pair525,decouple463]
  simp only [map337,twist337,map_mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.data525
#print axioms Erdos366.Skeleton.Neutral.raw525
#print axioms Erdos366.Skeleton.Neutral.pair525
#print axioms Erdos366.Skeleton.Neutral.factors525
