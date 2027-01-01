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

variable [Fintype D] [Fintype D'] [Fintype X] [Fintype J] [Nonempty X]
    {F B : Type} [Field F] [CharZero F] [IsAlgClosed F] [Field B]
    (ι : K →+* F) (H : ℝ) (σ : F →+* B)
local notation "Y₀" => P.rig ι 1 H true b
local notation "Y₁" => Mux.rig L₀ ι 1 H true b
local notation "R₀" => recode290 (Rig.trial Y₀) (route290 P b)
local notation "R₁" => recode290 (Rig.trial Y₁) (route290 L₀ b)
local notation "p₀" => rename565 P e b
local notation "a₀" => assign565 P e b
local notation "k₀" => idx565 P e b

omit [Fintype X] [Nonempty X] in
theorem signal568 (z : ν₀ → B) (x : P.Assign b) (i : D') :
    (Y₁).signal σ (sig (send290 (route290 L₀ b) (z ∘ p₀))) i (a₀ x) =
    (Y₀).signal σ (sig (send290 (route290 P b) z)) (e i) x := by
  unfold Rig.signal
  refine Finset.sum_congr rfl fun t _ => ?_
  exact congrArg₂ (· * ·) (path566 P e b z (.inl ⟨i,t⟩))
    (congrArg σ (coeff565 P e b ι i x t))

omit [Fintype D] [Fintype D'] [Fintype X] [Fintype J] [Nonempty X] [CharZero F] [IsAlgClosed F] in
theorem marker568 (z : ν₀ → B) (i : D') (j : Fin (Nat.card (P.Assign b))) :
    PowerPrice.mark (send290 (route290 L₀ b) (z ∘ p₀)) i (tag565 P e b j) =
    PowerPrice.mark (send290 (route290 P b) z) (e i) j := by
  unfold PowerPrice.mark
  have h : (tag565 P e b j).val = j.val := rfl
  rw [h]
  split
  · rfl
  · rw [path566]
    change send290 (route290 P b) z (.inr (e i,(tag565 P e b).symm (tag565 P e b j))) = _
    rw [Equiv.symm_apply_apply]

theorem factor568 (z : ν₀ → B) (x : P.Assign b)
    (k : D → Fin (Nat.card (P.Assign b))) (i : D') :
    MvPolynomial.eval₂Hom σ (z ∘ p₀) ((R₁).coeff i (k₀ k i) (a₀ x)) =
      MvPolynomial.eval₂Hom σ z ((R₀).coeff (e i) (k (e i)) x) := by
  change MvPolynomial.eval₂Hom σ (z ∘ p₀)
    (bind290 (route290 L₀ b) ((Y₁).trial.coeff i (tag565 P e b (k (e i))) (a₀ x))) =
    MvPolynomial.eval₂Hom σ z (bind290 (route290 P b) ((Y₀).trial.coeff (e i) (k (e i)) x))
  rw [eval290,eval290,Rig.trial_eval,Rig.trial_eval,marker568,signal568]
  rfl

theorem gears568 (z : ν₀ → B) (x : P.Assign b)
    (k : D → Fin (Nat.card (P.Assign b))) :
    MvPolynomial.eval₂Hom σ (z ∘ p₀) ((R₁).gears.coeff (a₀ x) (k₀ k)) =
      MvPolynomial.eval₂Hom σ z ((R₀).gears.coeff x k) := by
  change MvPolynomial.eval₂Hom σ (z ∘ p₀) (∏ i, (R₁).coeff i (k₀ k i) (a₀ x)) =
    MvPolynomial.eval₂Hom σ z (∏ i, (R₀).coeff i (k i) x)
  rw [map_prod,map_prod]
  exact Fintype.prod_equiv e _ _ (factor568 P e b ι H σ z x k)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.signal568
#print axioms Erdos366.Skeleton.Neutral.marker568
#print axioms Erdos366.Skeleton.Neutral.factor568
#print axioms Erdos366.Skeleton.Neutral.gears568
