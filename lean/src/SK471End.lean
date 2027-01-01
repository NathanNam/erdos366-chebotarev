import SK332End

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
variable {S X F μ E B : Type} [Field F] [Field E] [Field B] {ι : S → Type}
  [Fintype S] [∀ s, Fintype (ι s)] [Finite X] [Nonempty X]
  (R : Rig F X ι) (path : Var X ι → Finset μ) (U : Finset μ)
  (jF : F →+* E)
local notation "Y₀" => recode290 R.trial path
local notation "J₀" => (S → Fin (Nat.card X))
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

theorem product471 (x : X) (k : J₀) :
    MvPolynomial.map jF ((Y₀).gears.coeff x k) =
      (recode290 (mapped332 R jF).trial path).gears.coeff x k := by
  change MvPolynomial.map jF (∏ s : S, (Y₀).coeff s (k s) x) =
    ∏ s : S, (recode290 (mapped332 R jF).trial path).coeff s (k s) x
  rw [map_prod]
  exact Finset.prod_congr rfl fun s _ => match332 R path jF s (k s) x

variable (A : Rig E X ι) (ha : mapped332 R jF = A)
    (P : X → (S → Fin (Nat.card X)) → MvPolynomial (Option μ ⊕ ↥(unitSet302 U)) F) (Q : X → (S → Fin (Nat.card X)) → MvPolynomial (Option μ ⊕ ↥(unitSet302 U)) E)
    (hp : ∀ x k, MvPolynomial.map jF (P x k) = Q x k)
    (σ : E →+* B) (z : Option μ → B)
local notation "Y₁" => recode290 A.trial path

include ha hp in
theorem eval471 (x : X) (k : J₀) :
    original300 Y₀ U P (σ.comp jF) z x k = original300 Y₁ U Q σ z x k := by
  subst A
  unfold original300
  rw [← product471 R path jF x k,← hp x k,MvPolynomial.eval₂Hom_map_hom,
    MvPolynomial.eval₂Hom_map_hom]

include ha hp in
theorem family471 :
    (⟨(Y₀).gears.idx,(Y₀).gears.lay,original300 Y₀ U P (σ.comp jF) z⟩ : Fam B X) =
    (⟨(Y₁).gears.idx,(Y₁).gears.lay,original300 Y₁ U Q σ z⟩ : Fam B X) := by
  subst A
  have h : original300 Y₀ U P (σ.comp jF) z =
      original300 (recode290 (mapped332 R jF).trial path) U Q σ z :=
    funext fun x => funext fun k => eval471 R path U jF _ rfl P Q hp σ z x k
  exact congrArg (fun a => (⟨(Y₀).gears.idx,(Y₀).gears.lay,a⟩ : Fam B X)) h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.product471
#print axioms Erdos366.Skeleton.Neutral.eval471
#print axioms Erdos366.Skeleton.Neutral.family471
