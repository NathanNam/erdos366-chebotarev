import SK530End
import SK520End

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
  (P : Mux K A J (Fin 2 × I) N) (b : ℝ)
variable [Fintype I] [Fintype X] [Fintype J]
local notation "ν₀" => Var (P.Assign b) P.Term

variable [Nonempty X]
open scoped Matrix.Norms.L2Operator BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [NumberField K] [IsGalois ℚ K]
    (ι : K →+* F) (φ : K →+* ℂ) (W : I → Frame442 F N) (H : ℝ)

variable [DecidableEq I]
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
local notation "R₀" => P.rig ι 1 H true b
local notation "Y₀" => recode290 (Rig.trial R₀) (route290 P b)
local notation "A[" k "]" => sub521 P k

def batch531 (x : P.Assign b) (k : I) : Data382 V₀ N :=
  data525 P k b (packet444 A[k] b (mirror446 ι φ) (W k) (project521 P k b x))

local notation "ℒ₀" => batch531 P b ι φ W

omit [Nonempty X] [DecidableEq I] in
theorem constants531 (x x₀ : P.Assign b) (k : I) :
    (ℒ₀ x k).c = (ℒ₀ x₀ k).c ∧ (ℒ₀ x k).C = (ℒ₀ x₀ k).C ∧
    (ℒ₀ x k).r = (ℒ₀ x₀ k).r ∧ (ℒ₀ x k).s = (ℒ₀ x₀ k).s ∧
    (ℒ₀ x k).t = (ℒ₀ x₀ k).t := by
  simp [batch531,data525,packet444,build442]

theorem joint531 (n B : ℕ) (hB : 0 < B) (hb : 0 < b) (x₀ : P.Assign b) :
    let D : V₀ := MvPolynomial.X (Sum.inl none)
    let z := fun x k => pair516 P b R₀ f₀ n D x k (ℒ₀ x k)
    let lines := fun x (i : Fin 2 × I) => line382 (z x i.2) i.1
    let W₀ := (1-D) • Matrix.blockDiagonal (fun k => matrix382 (z x₀ k).x)
    ∃ Q : P.Assign b → (Fin 2 × I → Fin (Nat.card (P.Assign b))) → V₀,
      (∀ x k, (∀ i, k i = 0) → Q x k = 0) ∧
      (∀ (L₀ : PriceModel) [Algebra ℚ L₀.K] (σ : F →+* L₀.K) (v : Option ν₀ → L₀.K)
        (a : Plane), (∀ i, (Y₀).site i = a) →
      let ψ := ev331 U₀ σ v
      let y := fun i x => ψ (lines x i)
      (∀ q : ℚ, L₀.av (algebraMap ℚ L₀.K q) ≤ 1) →
      (∀ i x, L₀.av (y i x) ≤ 1) → (∀ i j, L₀.av (ψ (W₀ i j)) ≤ 1) →
      (∀ i k, L₀.av (PowerPrice.mark (send290 (route290 P b) (v ∘ some)) i k) ≤ 1) →
      (⟨(Y₀).gears.idx,(Y₀).gears.lay,original300 Y₀ U₀ Q σ v⟩ : Fam L₀.K (P.Assign b)) ∈
        (∑ i, (Leg.power L₀ (y i)).atSite a).lower) ∧
      ∀ (τ : F →+* ℂ) (z : Option ν₀ → ℂ) {m : ℕ} (w : F)
        {α M : ℝ} {r : I → ℝ} {C : Fin 2 × I → ℝ}
        {R : Fin 2 × I → Fin (N+1) → ℝ} {T : Fin N → ℝ},
      C = (fun i => -(Real.log (b*(P.weight i * Real.exp (-2*α))/B))/2) →
      ∀ (_hw : w^(2*(m+1)) = 1)
    (_hv : InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι))
    (_hp : ∀ k s, (P.win (partner431 s,k)).cut.I ≤ (P.win (s,k)).cut.J)
    (_hd : ∀ k s, (P.win (s,k)).d = 1)
    (hr : ∀ k, r k < 1) (h : ∀ k, sizes458 τ (W k) (fun i => R (i,k)) T (r k))
    (_hW : ∀ k, reality459 τ (W k))
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l =>
      shift384 P b C R T l - b*sensorF210 P b α l)))
    {ε δ : ℝ} (_hg : ∀ k x, good450 m n (z none) (τ w) ε δ
      (tail455 A[k] b τ (z ∘ Option.map (slot522 P k b)) x 0 (W k).r) (tail455 A[k] b τ (z ∘ Option.map (slot522 P k b)) x 1 (W k).s)
      (List.ofFn (rows458 A[k] b τ (z ∘ Option.map (slot522 P k b)) ι (W k) (hr k) (h k)
        (shell522 P k b C R T α M z hz) x))),
      letI := Fintype.ofFinite (P.Assign b)
      ∃ g : cycle466 m N → P.Assign b → ℝ, (∀ j x, 0 ≤ g j x) ∧
        (𝔼 j, 𝔼 x, g j x) ≤ (B:ℝ)*((1+ε)*(∑ k, mean468 A[k] τ ι (W k)) +
          Fintype.card I * δ) + (Fintype.card (Fin 2 × I) : ℝ)*(1+Real.log (Nat.card (P.Assign b))) ∧
        ∀ j x, (∑ᶠ l, ‖original300 Y₀ U₀ Q τ
          (fun o => τ (lift209 (phases526 P b w j) o) * z o) x l‖^2) ≤ Real.exp (2*g j x) := by
  intro D pairs lines W₀
  obtain ⟨Q,h₀,hl,hh⟩ := price520 P b R₀ n B hB hb ℒ₀ x₀
  refine ⟨Q,h₀,hl,?_⟩
  intro τ z m w α M r C R T hC hw hv hp hd hr h hW hz ε δ hg
  let := Fintype.ofFinite (P.Assign b)
  let a := (Fintype.card (Fin 2 × I) : ℝ)*(1+Real.log (Nat.card (P.Assign b)))
  let g := fun (j : cycle466 m N) (x : P.Assign b) =>
    (B:ℝ)*(∑ k, value529 P k b ι φ (W k) H n x τ z w j)/2 + a
  obtain ⟨hn,hm⟩ := batch530 P b ι φ W H n τ z w B a hw hv hp hd hr h hW hz hg
  have hpoint (j : cycle466 m N) (x : P.Assign b) :
      0 ≤ g j x ∧ (∑ᶠ l, ‖original300 Y₀ U₀ Q τ
          (fun o => τ (lift209 (phases526 P b w j) o) * z o) x l‖^2) ≤ Real.exp (2*g j x) := by
    let ψ := turn529 P b τ z w j
    have hD : ψ D = z none := by
      simp [D,ψ, turn529,ev331,lift209]
    have hp' := hh α (phases526 P b w j) (legal526 P b w j hw) τ z
      (shift384 P b C R T) M (fun _ _ => rfl) hz x
      (fun k => a529 P k b ι φ (W k) x) (fun k => d529 P k b ι φ (W k) x)
      (fun k => inner529 P k b ι φ (W k) H n x)
      (fun k => (constants531 P b ι φ W x x₀ k).1)
      (fun k => (constants531 P b ι φ W x x₀ k).2.1)
      (fun k => (constants531 P b ι φ W x x₀ k).2.2.1)
      (fun k => (constants531 P b ι φ W x x₀ k).2.2.2.1)
      (fun k => (constants531 P b ι φ W x x₀ k).2.2.2.2)
      (fun k => factors525 P k b ι H n x
        (packet444 A[k] b (mirror446 ι φ) (W k) (project521 P k b x)))
    have he : ∀ k, ‖block341 (ψ D) (map337 ψ (inner529 P k b ι φ (W k) H n x))‖ < 1 := by
      rw [hD]
      exact fun k => (hn x j k).2.2
    rw [hC] at hn
    have ht := hp' (fun k => (hn x j k).1) (fun k => (hn x j k).2.1) he
    have heq : (B:ℝ)*(∑ k, value338 (ψ D) (map337 ψ (inner529 P k b ι φ (W k) H n x)))/2 + a =
        g j x := by
      rw [hD]
      rfl
    exact ⟨ht.1.trans_eq heq,ht.2.trans_eq (congrArg (fun t => Real.exp (2*t)) heq)⟩
  exact ⟨g,fun j x => (hpoint j x).1,hm,fun j x => (hpoint j x).2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.batch531
#print axioms Erdos366.Skeleton.Neutral.constants531
#print axioms Erdos366.Skeleton.Neutral.joint531
