import SK331End
import SK333End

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
variable {N : ℕ} {B I : Type} [CommRing B]

/-- A layer can mix all the sensors. At the base point the transfer
is diagonal, and the entire perturbation is multiplied by w. -/
def state334 (a e : Fin (N+1) → I → B) (w : B)
    (corr : Fin N → (I → B) → I → B) (j : Fin (N+1)) : I → B :=
  Fin.reverseInduction (motive:=fun _ => I → B) (a (Fin.last N))
    (fun i v s => a i.castSucc s + e i.succ s * v s + w * corr i v s) j

theorem last334 (a e : Fin (N+1) → I → B) (w : B)
    (corr : Fin N → (I → B) → I → B) :
    state334 a e w corr (Fin.last N) = a (Fin.last N) := by
  rw [state334,Fin.reverseInduction_last]

theorem transfer334 (a e : Fin (N+1) → I → B) (w : B)
    (corr : Fin N → (I → B) → I → B) (i : Fin N) (s : I) :
    state334 a e w corr i.castSucc s =
      a i.castSucc s + e i.succ s * state334 a e w corr i.succ s +
        w*corr i (state334 a e w corr i.succ) s := by
  unfold state334
  rw [Fin.reverseInduction_castSucc]

theorem ideal334 (a e : Fin (N+1) → I → B) (w : B)
    (corr : Fin N → (I → B) → I → B) (i : Fin N) (s : I) :
    w ∣ state334 a e w corr i.castSucc s -
      (a i.castSucc s + e i.succ s * state334 a e w corr i.succ s) := by
  rw [transfer334,add_sub_cancel_left]
  exact dvd_mul_right _ _

end

open Gauss PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J D : Type} [Field K]  {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N) (b : ℝ)
  {F : Type} [Field F] [Algebra ℚ F] (R : Rig F (P.Assign b) P.Term)

local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 8500000

open Erdos366.Hermite
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "w₀" => diff331 (F:=F) U₀
local notation "Y₀" => recode290 R.trial (route290 P b)
local notation "P₀" => P.Assign b


def send334 (C : (P₀) → Fin N → (D → MvPolynomial (Option ν[b] ⊕ ↥(unitSet302 U₀)) F) → D → MvPolynomial (Option ν[b] ⊕ ↥(unitSet302 U₀)) F) (x : P₀) (s : D) : MvPolynomial (Option ν[b] ⊕ ↥(unitSet302 U₀)) F :=
  edge333 P b f₀ s 0 *
    state334 (fun j t => local333 P b R f₀ x t j) (fun j t => edge333 P b f₀ t j) w₀ (C x) 0 s

omit [Algebra ℚ F] [Fintype X] [Nonempty X] [Fintype J] in
theorem wire334 (C : (P₀) → Fin N → (D → MvPolynomial (Option ν[b] ⊕ ↥(unitSet302 U₀)) F) → D → MvPolynomial (Option ν[b] ⊕ ↥(unitSet302 U₀)) F) (x : P₀) (s : D) :
    w₀ ∣ send334 P b R C x s - f₀ (bind290 (route290 P b) (signal250 R x s)) := by
  let a := fun j t => local333 P b R f₀ x t j
  let e := fun j t => edge333 P b f₀ t j
  refine chain333 P b R f₀ x s w₀ (fun j => state334 a e w₀ (C x) j s) ?_ ?_
  · rw [last334]
  · exact fun i => ideal334 a e w₀ (C x) i s

theorem window334 (C : (P₀) → Fin N → (D → MvPolynomial (Option ν[b] ⊕ ↥(unitSet302 U₀)) F) → D → MvPolynomial (Option ν[b] ⊕ ↥(unitSet302 U₀)) F) (m : ℕ) (H : P₀ → Matrix D D (MvPolynomial (Option ν[b] ⊕ ↥(unitSet302 U₀)) F)) :
    ∃ Q : P₀ → (D → Fin (Nat.card (P₀))) → MvPolynomial (Option ν[b] ⊕ ↥(unitSet302 U₀)) F,
      (∀ x k, (∀ i, k i = 0) → Q x k = 0) ∧
      ∀ (B : Type) [Field B] [Algebra ℚ B] (σ : F →+* B) (z : Option ν[b] → B) x k,
        original300 Y₀ U₀ Q σ z x k =
          (∏ s : D, PowerPrice.mark (send290 (route290 P b) (z ∘ some)) s (k s)) *
          hermiteR m (ev331 U₀ σ z ∘ send334 P b R C x)
            ((w₀ • H x).map (ev331 U₀ σ z)) (index250 (X:=P₀) k) := by
  refine exact331 R (route290 P b) U₀ m (send334 P b R C) (fun x => w₀ • H x)
    (wire334 P b R C) ?_
  intro x i j
  rw [Matrix.smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.state334
#print axioms Erdos366.Skeleton.Neutral.last334
#print axioms Erdos366.Skeleton.Neutral.transfer334
#print axioms Erdos366.Skeleton.Neutral.ideal334
#print axioms Erdos366.Skeleton.Neutral.send334
#print axioms Erdos366.Skeleton.Neutral.wire334
#print axioms Erdos366.Skeleton.Neutral.window334
