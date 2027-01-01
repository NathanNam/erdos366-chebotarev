import SK566End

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


open PowerPrice WindowPrice Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J D D' : Type} [Field K] {A : Env X} {N : ℕ}
    (P : Mux K A J D N) (e : D' ≃ D) (b : ℝ)
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
local notation "L₀" => shuffle565 P e
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "ν₁" => Var (Mux.Assign L₀ b) (Mux.Term L₀)

variable [Fintype D] [Fintype D']
local notation "U₀" => noise298 P b
local notation "U₁" => noise298 L₀ b
variable {F : Type} [Field F]
local notation "V₀" => aux342 P b F
local notation "V₁" => aux342 L₀ b F

def unit567 (u : ↥(unitSet302 U₁)) : ↥(unitSet302 U₀) :=
  ⟨Option.map (rename565 P e b) u.val,by
    obtain ⟨v,hv,he⟩ := mem302 u.prop
    rw [← he]
    exact member443 ((noise566 P e b v).mpr hv)⟩

def lift567 : V₁ →+* V₀ :=
  (MvPolynomial.rename (Sum.map (Option.map (rename565 P e b)) (unit567 P e b))).toRingHom

local notation "σ₀" => lift567 (F:=F) P e b

theorem eval567 {B : Type} [Field B] (τ : F →+* B) (z : Option ν₀ → B) (p : V₁) :
    ev331 U₀ τ z (σ₀ p) = ev331 U₁ τ (z ∘ Option.map (rename565 P e b)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [lift567,ev331]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | mul_X a i ha =>
    rw [map_mul,map_mul,map_mul,ha]
    cases i <;> simp [lift567,ev331,unit567]

def move567 (Q : Mux.Assign L₀ b → (D' → Fin (Nat.card (Mux.Assign L₀ b))) → V₁)
    (x : P.Assign b) (k : D → Fin (Nat.card (P.Assign b))) : V₀ :=
  σ₀ (Q (assign565 P e b x) (idx565 P e b k))

theorem zero567 [Fintype X] [Fintype J] [Nonempty X]
    (Q : Mux.Assign L₀ b → (D' → Fin (Nat.card (Mux.Assign L₀ b))) → V₁)
    (hQ : ∀ x k, (∀ i, k i = 0) → Q x k = 0) (x : P.Assign b)
    (k : D → Fin (Nat.card (P.Assign b))) (h : ∀ i, k i = 0) :
    move567 P e b Q x k = 0 := by
  rw [move567,hQ _ _ (zero565 P e b k h),map_zero]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unit567
#print axioms Erdos366.Skeleton.Neutral.lift567
#print axioms Erdos366.Skeleton.Neutral.eval567
#print axioms Erdos366.Skeleton.Neutral.move567
#print axioms Erdos366.Skeleton.Neutral.zero567
