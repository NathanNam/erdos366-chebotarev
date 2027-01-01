import SK517End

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
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J D : Type} [Fintype D] [Field K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J D N) (b : ℝ)
  {F : Type} [Field F] [Algebra ℚ F] (R : Rig F (P.Assign b) P.Term)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
local notation "Y₀" => recode290 R.trial (route290 P b)
set_option maxHeartbeats 9500000

theorem body679 (m : ℕ) (lines : P.Assign b → D → V₀)
    (hy₀ : ∀ x i, diff331 (F:=F) U₀ ∣ lines x i - f₀ (bind290 (route290 P b) (signal250 R x i)))
    (Z : Matrix D D V₀) :
    let W := diff331 (F:=F) U₀ • Z
    ∃ Q : P.Assign b → (D → Fin (Nat.card (P.Assign b))) → V₀,
      (∀ x k, (∀ i, k i = 0) → Q x k = 0) ∧
      (∀ (B : Type) [Field B] [Algebra ℚ B] (σ : F →+* B) (v : Option ν[b] → B) x k,
        original300 Y₀ U₀ Q σ v x k =
          (∏ s : D, PowerPrice.mark (send290 (route290 P b) (v ∘ some)) s (k s)) *
          hermiteR m (ev331 U₀ σ v ∘ lines x) (W.map (ev331 U₀ σ v))
            (index250 (X:=P.Assign b) k)) ∧
      ∀ (L₀ : PriceModel) [Algebra ℚ L₀.K] (σ : F →+* L₀.K) (v : Option ν[b] → L₀.K)
        (a : Plane), (∀ i, (Y₀).site i = a) →
      let φ := ev331 U₀ σ v
      let y := fun i x => φ (lines x i)
      (∀ q : ℚ, L₀.av (algebraMap ℚ L₀.K q) ≤ 1) →
      (∀ i x, L₀.av (y i x) ≤ 1) → (∀ i j, L₀.av (φ (W i j)) ≤ 1) →
      (∀ i k, L₀.av (PowerPrice.mark (send290 (route290 P b) (v ∘ some)) i k) ≤ 1) →
      (⟨(Y₀).gears.idx,(Y₀).gears.lay,original300 Y₀ U₀ Q σ v⟩ : Fam L₀.K (P.Assign b)) ∈
        (∑ i, (Leg.power L₀ (y i)).atSite a).lower := by
  intro W
  have hZ : ∀ _x : P.Assign b, ∀ i j, diff331 (F:=F) U₀ ∣ W i j := by
    intro x i j
    rw [show W = diff331 (F:=F) U₀ • Z from rfl,Matrix.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  obtain ⟨Q,h₀,hh⟩ := exact331 R (route290 P b) U₀ m lines (fun _ => W) hy₀ hZ
  refine ⟨Q,h₀,hh,?_⟩
  intro L₀ _ σ v a ha φ y hq hy hw hm
  rw [← sameSite255]
  refine fold392 Y₀ a ha _ (original300 Y₀ U₀ Q σ v) ?_
  intro k
  simp_rw [hh L₀.K σ v]
  exact leg392 hq m y (W.map φ) hy hw (fun i => PowerPrice.mark
    (send290 (route290 P b) (v ∘ some)) i (k i)) (fun i => hm i _) (index250 (X:=P.Assign b) k)



end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.body679
