import SK522End
import SK516End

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

omit [Fintype X] [Fintype J] in
theorem split523 {D : Type} [Fintype D] (Q : Mux K A J D N) (b : ℝ)
    {v : Var (Q.Assign b) Q.Term} (hv : v ∈ noise298 Q b) :
    ∃ (i : D) (j : Fin (N+1)) (a : Q.Piece i), (.inl ⟨i,j,some a⟩ : Var (Q.Assign b) Q.Term) = v := by
  obtain ⟨⟨i,j,a⟩,_,rfl⟩ := Finset.mem_image.mp hv
  exact ⟨i,j,a,rfl⟩

def unit523 (u : ↥(unitSet302 U₁)) : ↥(unitSet302 U₀) :=
  ⟨Option.map (slot522 P k b) u.val,by
    obtain ⟨v,hv,he⟩ := mem302 u.prop
    obtain ⟨i,j,a,rfl⟩ := split523 S₀ b hv
    rw [← he]
    exact member443 (mem432 P b (i,k) j a)⟩

def lift523 : V₁ →+* V₀ :=
  (MvPolynomial.rename (Sum.map (Option.map (slot522 P k b)) (unit523 P k b))).toRingHom

local notation "σ₀" => lift523 (F:=F) P k b

theorem eval523 {B : Type} [Field B] (τ : F →+* B) (z : Option ν₀ → B) (p : V₁) :
    ev331 U₀ τ z (σ₀ p) = ev331 U₁ τ (z ∘ Option.map (slot522 P k b)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [lift523,ev331]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | mul_X a i ha =>
    rw [map_mul,map_mul,map_mul,ha]
    cases i <;> simp [lift523,ev331,unit523]

theorem edge523 (i : Fin 2) (j : Fin (N+1)) :
    σ₀ (edge333 S₀ b f₁ i j) = edge333 P b f₀ (i,k) j := by
  simp [edge333,ins331,lift523,pulse290,slot522]
  rfl

variable [CharZero F] [IsAlgClosed F] (ι : K →+* F) (H : ℝ)
theorem local523 (x : P.Assign b) (i : Fin 2) (j : Fin (N+1)) :
    σ₀ (local333 S₀ b ((S₀).rig ι 1 H true b) f₁ (project521 P k b x) i j) =
      local333 P b (P.rig ι 1 H true b) f₀ x (i,k) j := by
  unfold local333
  rw [map_add,map_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp [ins331,lift523,Mux.rig,coeff521]
    rfl
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    simp [ins331,lift523,slot522,Mux.rig,coeff521]
    rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.split523
#print axioms Erdos366.Skeleton.Neutral.unit523
#print axioms Erdos366.Skeleton.Neutral.lift523
#print axioms Erdos366.Skeleton.Neutral.eval523
#print axioms Erdos366.Skeleton.Neutral.edge523
#print axioms Erdos366.Skeleton.Neutral.local523
