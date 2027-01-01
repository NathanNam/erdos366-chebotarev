import SK302End
import SK250RigField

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


open Gauss PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {S X F μ ν B : Type} [Field F] [Field B] {ι : S → Type}
  [Fintype S] [∀ s, Fintype (ι s)] [Finite X] [Nonempty X]
  (R : Rig F X ι) (path : Var X ι → Finset μ) (U : Finset μ)
  (φ : F →+* B)
local notation "Y₀" => recode290 R.trial path
local notation "k₀" => (Fin.mk 0 Nat.card_pos : Fin (Nat.card X))

def mapped332 : Rig B X ι where
  env := R.env
  tap := R.tap
  top := R.top
  coeff s i x := φ (R.coeff s i x)
  tap_zero := R.tap_zero
  integral s i x := IsIntegral.map φ.toIntAlgHom (R.integral s i x)

theorem bind332 (p : ν → Finset μ) (Q : MvPolynomial ν F) :
    MvPolynomial.map φ (bind290 p Q) = bind290 p (MvPolynomial.map φ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [bind290]
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,map_mul,hf]
    simp [bind290,send290]

theorem one332 (s : S) (x : X) : (Y₀).coeff s k₀ x = 1 := by
  change bind290 path (R.trial.coeff s k₀ x) = 1
  simp [Rig.trial,PowerPrice.mark]

def protect332 (n : ℕ) :=
  shield297 Y₀ (fun _ => k₀) (one332 R path) U n

theorem match332 (s : S) (k : Fin (Nat.card X)) (x : X) :
    MvPolynomial.map φ ((Y₀).coeff s k x) =
      (recode290 (mapped332 R φ).trial path).coeff s k x := by
  change MvPolynomial.map φ (bind290 path (R.trial.coeff s k x)) =
    bind290 path ((mapped332 R φ).trial.coeff s k x)
  rw [bind332]
  simp only [Rig.trial,map_mul,map_pow,Rig.signal,map_sum,sig,MvPolynomial.map_X,
    MvPolynomial.map_C,mapped332]
  unfold PowerPrice.mark
  split <;> simp

theorem protect_map332 (n : ℕ) :
    extend197 φ (protect332 R path U n) = protect332 (mapped332 R φ) path U n := by
  let Q := recode290 (mapped332 R φ).trial path
  have hm (s : S) (k : Fin (Nat.card X)) :
      MvPolynomial.map φ (mult297 Y₀ (fun _ => k₀) U n s k) =
        mult297 Q (fun _ => k₀) U n s k := by
    unfold mult297
    by_cases hk : k = k₀
    · erw [ite_eq_left hk, ite_eq_left hk, map_one]
    · erw [ite_eq_right hk, ite_eq_right hk]
      simp [mask297]
  have he : (fun (s : S) (k : Fin (Nat.card X)) (x : X) =>
      MvPolynomial.map φ (mult297 Y₀ (fun _ => k₀) U n s k * (Y₀).coeff s k x)) =
      (fun s k x => mult297 Q (fun _ => k₀) U n s k * Q.coeff s k x) := by
    funext s k x
    rw [map_mul,hm,match332]
  unfold protect332 extend197 shield297
  congr 1


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mapped332
#print axioms Erdos366.Skeleton.Neutral.bind332
#print axioms Erdos366.Skeleton.Neutral.one332
#print axioms Erdos366.Skeleton.Neutral.protect332
#print axioms Erdos366.Skeleton.Neutral.match332
#print axioms Erdos366.Skeleton.Neutral.protect_map332
