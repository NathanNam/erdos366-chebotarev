import SK382End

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


section
open Gauss PowerPrice Finset
variable {K X J F L I : Type} [Field K] [Field F] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2 × I) N) (b : ℝ) (R : Rig F (P.Assign b) P.Term)
    [CommRing L] (φ : MvPolynomial (Var (P.Assign b) P.Term) F →+* L)

def pair516 (m : ℕ) (D : L) (x : P.Assign b) (k : I) (U : Data382 L N) : Raw337 L :=
  final381 m D U.c U.C U.H U.B (local333 P b R φ x (0,k)) (local333 P b R φ x (1,k))
    (edge333 P b φ (0,k)) (edge333 P b φ (1,k)) U.r U.s U.t

theorem wire516 (m : ℕ) (D : L) (x : P.Assign b) (k : I) (U : Data382 L N) (i : Fin 2) :
    1-D ∣ line382 (pair516 P b R φ m D x k U) i - φ (bind290 (route290 P b) (signal250 R x (i,k))) := by
  rw [signal333]
  have h := anchor381 m D U.c U.C U.H U.B (local333 P b R φ x (0,k)) (local333 P b R φ x (1,k))
    (edge333 P b φ (0,k)) (edge333 P b φ (1,k)) U.r U.s U.t
  fin_cases i
  · exact h.1
  · exact h.2

end

open Gauss PowerPrice Erdos366.Hermite
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J I : Type} [Fintype I] [DecidableEq I] [Field K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J (Fin 2 × I) N) (b : ℝ)
  {F : Type} [Field F] [Algebra ℚ F] (R : Rig F (P.Assign b) P.Term)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
local notation "Y₀" => recode290 R.trial (route290 P b)
set_option maxHeartbeats 9500000

theorem window516 (n m : ℕ) (L : P.Assign b → I → Data382 V₀ N) (x₀ : P.Assign b) :
    let z := fun x k => pair516 P b R f₀ n (MvPolynomial.X (Sum.inl none)) x k (L x k)
    let y := fun x (i : Fin 2 × I) => line382 (z x i.2) i.1
    let W := diff331 (F:=F) U₀ • Matrix.blockDiagonal (fun k => matrix382 (z x₀ k).x)
    ∃ Q : P.Assign b → (Fin 2 × I → Fin (Nat.card (P.Assign b))) → V₀,
      (∀ x k, (∀ i, k i = 0) → Q x k = 0) ∧
      ∀ (B : Type) [Field B] [Algebra ℚ B] (σ : F →+* B) (v : Option ν[b] → B) x k,
        original300 Y₀ U₀ Q σ v x k =
          (∏ s : Fin 2 × I, PowerPrice.mark (send290 (route290 P b) (v ∘ some)) s (k s)) *
          hermiteR m (ev331 U₀ σ v ∘ y x) (W.map (ev331 U₀ σ v))
            (index250 (X:=P.Assign b) k) := by
  intro z y W
  refine exact331 R (route290 P b) U₀ m y (fun _ => W)
    (fun x i => wire516 P b R f₀ n (MvPolynomial.X (Sum.inl none)) x i.2 (L x i.2) i.1) ?_
  intro x i j
  unfold W
  rw [Matrix.smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pair516
#print axioms Erdos366.Skeleton.Neutral.wire516
#print axioms Erdos366.Skeleton.Neutral.window516
