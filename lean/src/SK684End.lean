import SK681End
import SK683End
import SK679End
import SK446End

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


open Erdos366.Sim
variable {I D : Type} [Fintype D] [DecidableEq D]
    {bs : List (Erdos366.Chain.Link I D)} {e : D → I}
set_option maxHeartbeats 4200000
set_option maxRecDepth 17000

open Gauss PowerPrice Finset WindowPrice Erdos366.Change
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J D bs.length) (b : ℝ)
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)

open Matrix Erdos366.Head Erdos366.Chain Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable [Fintype J] [Fintype I] [Fintype X]
    (φ : K →+* ℂ) (C : D → ℝ) (R : D → Fin (bs.length+1) → ℝ)
    (T : Fin bs.length → ℝ) (p : D → ℝ) (μ : ℕ → D → ℂ)
local notation "ρ₀" => radii663 hb C R T
set_option maxHeartbeats 14000000
set_option maxRecDepth 33000

open scoped BigOperators
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Erdos366.Hermite
variable [Nonempty X] [DecidableEq I]
    [CharZero F] [IsAlgClosed F] [Algebra ℚ F] (ι a : K →+* F)
    (H : ℝ) (w η : F)
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "U₁" => noise298 P b
local notation "V₁" => aux342 P b F
local notation "Y₁" => recode290 (Rig.trial (P.rig ι 1 H true b)) (route290 P b)
local notation "Λ₁" => labels668 I bs.length N

variable [NumberField K] [IsGalois ℚ K]
set_option maxHeartbeats 28000000
set_option maxRecDepth 44000

theorem joint684 (hf : DenseRange φ)
    (hs : ∀ i, (P.win i).cut.J = (P.win i).cut.I) (hd : ∀ i, (P.win i).d = 1)
    (hp : ∀ i, 0 ≤ p i) (ha : Aligned ρ₀ (tail p) bs)
    (l : D → ℝ) (hi : Function.Injective l)
    (ho : ∀ i j, inlet (tail p) bs i j ≠ 0 → l j ≤ l i)
    (hc : ∀ i, (Real.exp (ρ₀ (e i)) : ℂ) = (Real.exp (C i) : ℂ) * inlet (tail p) bs i i)
    {ε δ : ℝ} (he : 0 < ε) (hδ : 0 < δ) :
    ∃ (M d : ℝ) (ps : Program I D K) (B : Matrix D D K)
      (r : D → MvPolynomial I K) (Z : Matrix D D (MvPolynomial I K)),
      0 ≤ M ∧ 0 < d ∧ Prepared ρ₀ (tail p) φ d bs ps ∧ Erdos366.Head.ordered l B ∧
      (∀ i, MvPolynomial.constantCoeff (r i) = 0) ∧
      (∀ i j, MvPolynomial.constantCoeff (Z i j) = 0) ∧ Z.IsSymm ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∀ (b : ℕ), 0 < b → ∀ H α : ℝ,
        C = (fun i => -(Real.log (P.weight i * Real.exp (-2*α)))/2) →
      letI := Fintype.ofFinite (P.Assign b)
      let U := noise298 P b
      let Y := recode290 (Rig.trial (P.rig ι 1 H true b)) (route290 P b)
      let lines := raw677 P b hb ι (mirror446 ι φ) ι ps B r H
      let W := matrix678 P b hb ι Z
      ∃ Q : P.Assign b → (D → Fin (Nat.card (P.Assign b))) → aux342 P b F,
      (∀ x k, (∀ i, k i = 0) → Q x k = 0) ∧
      (∀ (L₀ : PriceModel) [Algebra ℚ L₀.K] (σ : F →+* L₀.K)
        (v : Option (Var (P.Assign b) P.Term) → L₀.K)
        (a : Plane), (∀ i, Y.site i = a) →
        let ev := ev331 U σ v
        let y := fun i x => ev (lines x i)
        (∀ q : ℚ, L₀.av (algebraMap ℚ L₀.K q) ≤ 1) →
        (∀ i x, L₀.av (y i x) ≤ 1) → (∀ i j, L₀.av (ev (W i j)) ≤ 1) →
        (∀ i k, L₀.av (PowerPrice.mark (send290 (route290 P b) (v ∘ some)) i k) ≤ 1) →
        (⟨Y.gears.idx,Y.gears.lay,original300 Y U Q σ v⟩ : Fam L₀.K (P.Assign b)) ∈
          (∑ i, (Leg.power L₀ (y i)).atSite a).lower) ∧
      ∀ (τ : F →+* ℂ), τ.comp ι = φ →
      ∀ w η : F, IsPrimitiveRoot w n → IsPrimitiveRoot η 4 →
      ∀ m ≥ M, ∀ z : Option (Var (P.Assign b) P.Term) → ℂ,
        (∀ o, ‖z o‖ = Real.exp (o.elim (-m) (fun j => shift384 P b C R T j -
          (b:ℝ)*sensorF210 P b α j))) →
      let χ := phase683 (N:=n) bs e P b w η
      ∃ g : labels668 I bs.length n → P.Assign b → ℝ, (∀ j x, 0 ≤ g j x) ∧
        (𝔼 j, 𝔼 x, g j x) ≤ (b:ℝ)*((price668 P hb φ p μ + ε)/2 + δ) +
          (Fintype.card D : ℝ)*(1+Real.log (Nat.card (P.Assign b))) ∧
        ∀ j x, (∑ᶠ k, ‖original300 Y U Q τ (fun o => τ (lift209 (χ j) o) * z o) x k‖^2) ≤
          Real.exp (2*g j x) := by
  obtain ⟨M,d,ps,B,r,Z,hM,hd₀,hps,hB,hr,hZ,hS,hfit⟩ :=
    program681 P hb φ C R T p μ hf hs hd ha l hi ho hc hδ
  refine ⟨M,d,ps,B,r,Z,hM,hd₀,hps,hB,hr,hZ,hS,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),uniform668 P hb φ p hp μ hs hd he] with n hn hN
  refine ⟨hn,?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  intro b hb₀ H α hC U Y lines W
  let := Fintype.ofFinite (P.Assign b)
  have he₀ := prepared_edges ρ₀ (tail p) hps
  let t := (RingHom.comp (MvPolynomial.C : F →+* aux342 P b F) ι)
  let W₀ := Z.map (MvPolynomial.eval₂ t (coords675 (F:=F) P b hb))
  obtain ⟨Q,h₀,hq,hl⟩ := body679 P b (P.rig ι 1 H true b) b lines
    (rawAnchor677 P b hb ι (mirror446 ι φ) ι ps he₀ B r H) W₀
  refine ⟨Q,h₀,hl,?_⟩
  intro τ hτ w η hw hη m hm z hz
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb₀
  have hc' : C = fun i => -(Real.log ((b:ℝ)*(P.weight i * Real.exp (-2*α))/b))/2 := by
    rw [hC]
    funext i
    rw [mul_div_cancel_left₀ _ hb'.ne']
  refine cap683 P b hb τ z φ C R T p μ ι H w η hw hη lines W b hb₀ Q hb' α m ε δ
    hz hc' (hq ℂ τ) (hN τ ι hτ w η hw hη b H α m C R T z hz) ?_
  exact fun t ht x => hfit τ ι (mirror446 ι φ) hτ (place446 ι φ τ (by rw [hτ]))
    b H α m hm t ht x

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.joint684
