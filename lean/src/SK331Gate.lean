import SK330End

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


open Gauss PowerPrice Erdos366.Hermite
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {S X F μ B : Type} [Field F] {ι : S → Type}
  [Fintype S] [∀ s, Fintype (ι s)] [Finite X] [Nonempty X]
  (R : Rig F X ι) (path : Var X ι → Finset μ) (U : Finset μ)
  [Field B]
local notation "U₊" => unitSet302 U
local notation "V₊" => MvPolynomial (Option μ ⊕ ↥U₊) F
local notation "Y₀" => recode290 R.trial path

def ins331 : MvPolynomial μ F →+* V₊ :=
  (MvPolynomial.rename (fun i => Sum.inl (some i))).toRingHom

def diff331 : V₊ := 1 - MvPolynomial.X (Sum.inl none)

def ev331 (σ : F →+* B) (z : Option μ → B) : V₊ →+* B :=
  MvPolynomial.eval₂Hom σ (Sum.elim z (fun i : ↥U₊ => (z i)⁻¹))

theorem insert331 (σ : F →+* B) (z : Option μ → B) (P : MvPolynomial μ F) :
    ev331 U σ z (ins331 U P) = MvPolynomial.eval₂Hom σ (z ∘ some) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [ins331,ev331]
  | add A B hA hB => rw [map_add,map_add,map_add,hA,hB]
  | mul_X A i hA => rw [map_mul,map_mul,map_mul,hA]; simp [ins331,ev331]

theorem delta331 (σ : F →+* B) (z : Option μ → B) :
    ev331 U σ z (diff331 U) = 1-z none := by
  simp [diff331,ev331]

variable [Algebra ℚ F]

theorem evaluate331 (b : ℕ) (y : X → S → V₊) (Z : X → Matrix S S V₊)
    (hy : ∀ x i, diff331 U ∣ y x i - ins331 U (bind290 path (signal250 R x i)))
    (hz : ∀ x i j, diff331 U ∣ Z x i j) :
    ∃ P : X → (S → Fin (Nat.card X)) → V₊,
      (∀ x k, (∀ i, k i = 0) → P x k = 0) ∧
      ∀ (B : Type) [Field B] (σ : F →+* B) (z : Option μ → B) x k,
        original300 Y₀ U P σ z x k =
          MvPolynomial.eval₂Hom σ (send290 path (z ∘ some))
            (marks250 (X:=X) (F:=F) (ι:=ι) k) *
          ev331 U σ z (hermiteR b (y x) (Z x) (index250 (X:=X) k)) := by
  obtain ⟨P,h₀,h⟩ := gears330 R path b (ins331 U) (diff331 U) y Z hy hz
  refine ⟨P,h₀,?_⟩
  intro B _ σ z x k
  have he := congrArg (ev331 U σ z) (h x k)
  rw [map_mul,insert331,eval290,map_add,insert331,map_mul,delta331] at he
  exact he.symm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ins331
#print axioms Erdos366.Skeleton.Neutral.diff331
#print axioms Erdos366.Skeleton.Neutral.ev331
#print axioms Erdos366.Skeleton.Neutral.insert331
#print axioms Erdos366.Skeleton.Neutral.delta331
#print axioms Erdos366.Skeleton.Neutral.evaluate331
