import SK517End
import SK519End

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

open scoped Matrix.Norms.L2Operator

theorem price520 (n m : ℕ) (hm : 0 < m) (hb : 0 < b)
    (L : P.Assign b → I → Data382 V₀ N) (x₀ : P.Assign b) :
    let D : V₀ := MvPolynomial.X (Sum.inl none)
    let z := fun x k => pair516 P b R f₀ n D x k (L x k)
    let lines := fun x (i : Fin 2 × I) => line382 (z x i.2) i.1
    let W := (1-D) • Matrix.blockDiagonal (fun k => matrix382 (z x₀ k).x)
    ∃ Q : P.Assign b → (Fin 2 × I → Fin (Nat.card (P.Assign b))) → V₀,
      (∀ x k, (∀ i, k i = 0) → Q x k = 0) ∧
      (∀ (L₀ : PriceModel) [Algebra ℚ L₀.K] (σ : F →+* L₀.K) (v : Option ν[b] → L₀.K)
        (a : Plane), (∀ i, (Y₀).site i = a) →
      let φ := ev331 U₀ σ v
      let y := fun i x => φ (lines x i)
      (∀ q : ℚ, L₀.av (algebraMap ℚ L₀.K q) ≤ 1) →
      (∀ i x, L₀.av (y i x) ≤ 1) → (∀ i j, L₀.av (φ (W i j)) ≤ 1) →
      (∀ i k, L₀.av (PowerPrice.mark (send290 (route290 P b) (v ∘ some)) i k) ≤ 1) →
      (⟨(Y₀).gears.idx,(Y₀).gears.lay,original300 Y₀ U₀ Q σ v⟩ : Fam L₀.K (P.Assign b)) ∈
        (∑ i, (Leg.power L₀ (y i)).atSite a).lower) ∧
      ∀ (α : ℝ) (χ : ν[b] → F), phases209 χ →
      ∀ (τ : F →+* ℂ) (v : Option ν[b] → ℂ) (s : ν[b] → ℝ) (M : ℝ),
      (∀ i k, s (.inr (i,k)) = 0) →
      (∀ i, ‖v i‖ = Real.exp (i.elim (-M) (fun l => s l - b*sensorF210 P b α l))) →
      ∀ (x : P.Assign b) (p q : I → V₀) (w : I → Raw337 V₀),
      (∀ k, (L x k).c = (L x₀ k).c) → (∀ k, (L x k).C = (L x₀ k).C) →
      (∀ k, (L x k).r = (L x₀ k).r) → (∀ k, (L x k).s = (L x₀ k).s) →
      (∀ k, (L x k).t = (L x₀ k).t) →
      (∀ k, z x k = twist337 (p k) (q k) (w k)) →
      let u := fun o => τ (lift209 χ o) * v o
      let φ := ev331 U₀ τ u
      let C := fun i => -(Real.log (b*(P.weight i * Real.exp (-2*α))/m))/2
      let g := (m:ℝ)*(∑ k, value338 (φ D) (map337 φ (w k)))/2 +
        (Fintype.card (Fin 2 × I) : ℝ)*(1+Real.log (Nat.card (P.Assign b)))
      (∀ k, ‖(Real.exp (-C (0,k)):ℂ)*φ (p k)‖ = 1) →
      (∀ k, ‖(Real.exp (-C (1,k)):ℂ)*φ (q k)‖ = 1) →
      (∀ k, ‖block341 (φ D) (map337 φ (w k))‖ < 1) →
      0 ≤ g ∧ (∑ᶠ j, ‖original300 Y₀ U₀ Q τ u x j‖^2) ≤ Real.exp (2*g) := by
  intro D z lines W
  obtain ⟨Q,h₀,hh,hl⟩ := body517 P b R n m L x₀
  refine ⟨Q,h₀,hl,?_⟩
  intro α χ hχ τ v s M hs hv x p q w hc hd hr ht hu he u φ C g hp hq hx
  have hw : W = (1-D) • Matrix.blockDiagonal (fun k => matrix382 (z x k).x) :=
    matrix518 P b R f₀ n D x₀ x L hc hd hr ht hu
  have ha : (W.map φ).IsSymm ∧ ‖two251 C (W.map φ)‖ < 1 ∧
      Erdos366.Change.Q (two251 C (W.map φ)) (one251 C (φ ∘ lines x)) =
      ∑ k, value338 (φ D) (map337 φ (w k)) := by
    rw [hw]
    unfold lines
    simp_rw [he]
    exact cost519 φ C D p q w hp hq hx
  have h := actual342 P hb m hm α χ hχ τ v s M hs hv (φ ∘ lines x) (W.map φ)
    (fun j => original300 Y₀ U₀ Q τ u x j) (hh ℂ τ u x) ha.1 ha.2.1
  have hcost : (m:ℝ)*Erdos366.Change.Q (two251 C (W.map φ)) (one251 C (φ ∘ lines x)) / 2 +
      (Fintype.card (Fin 2 × I):ℝ)*(1+Real.log (Nat.card (P.Assign b))) = g := by
    rw [ha.2.2]
  exact ⟨h.1.trans_eq hcost,h.2.trans_eq (congrArg (fun t => Real.exp (2*t)) hcost)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.price520
