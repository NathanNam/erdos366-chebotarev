import SK461End
import SK462End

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


open Gauss PowerPrice Finset WindowPrice
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
    (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
set_option maxHeartbeats 8900000

variable [CharZero F] [IsAlgClosed F] (ι : K →+* F) (W : Frame442 F N)
    {α M : ℝ} {C : Fin 2 → ℝ} {R : Fin 2 → Fin (N+1) → ℝ} {T : Fin N → ℝ}
    {r : ℝ}
set_option maxHeartbeats 17000000
set_option maxRecDepth 24000

variable {m : ℕ} (w : F) (i k : Fin 2) (p : Fin N → Fin (2*(m+1)))
  [Fintype J] (H : ℝ)
local notation "Z₀" => spin453 P b w i k p τ z
local notation "σ₀" => ev331 U₀ τ Z₀
local notation "l₀" => local333 P b (P.rig ι 1 H true b) f₀
local notation "e₀" => edge333 P b f₀
open scoped ComplexConjugate

open Erdos366.Hermite OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped BigOperators Matrix.Norms.L2Operator
variable [NumberField K] [IsGalois ℚ K] [Fintype X] [Nonempty X] (φ : K →+* ℂ)
local notation "Y₀" => recode290 (Rig.trial (P.rig ι 1 H true b)) (route290 P b)
local notation "L₀" => packet444 P b (mirror446 ι φ) W
local notation "D₀" => (MvPolynomial.X (Sum.inl none) : V₀)
local notation "Path₀" => Fin N → Fin (2*(m+1))
set_option maxHeartbeats 430000
set_option maxRecDepth 32000

omit [NumberField K] [IsGalois ℚ K] [CharZero F] [IsAlgClosed F] in
theorem bridge463 (Y : Rig F (P.Assign b) P.Term) (n m : ℕ) (hm : 0 < m) (hb : 0 < b)
    (L : P.Assign b → Data382 V₀ N) (x₀ : P.Assign b)
    (hsame : shared431 P b L x₀)
    (Q : P.Assign b → (Fin 2 → Fin (Nat.card (P.Assign b))) → V₀) :
    let D : V₀ := MvPolynomial.X (Sum.inl none)
    let pair := fun x => pair382 P b Y f₀ n D x (L x)
    let W := diff331 (F:=F) U₀ • matrix382 (pair x₀).x
    (∀ (σ : F →+* ℂ) (v : Option (Var (P.Assign b) P.Term) → ℂ) x k,
        original300 (recode290 Y.trial (route290 P b)) U₀ Q σ v x k =
          (∏ s : Fin 2, PowerPrice.mark (send290 (route290 P b) (v ∘ some)) s (k s)) *
          hermiteR m (ev331 U₀ σ v ∘ line382 (pair x)) (W.map (ev331 U₀ σ v))
            (index250 (X:=P.Assign b) k)) →
    ∀ (χ : ν₀ → F), phases209 χ →
    ∀ (α M : ℝ) (C : Fin 2 → ℝ) (R : Fin 2 → Fin (N+1) → ℝ) (T : Fin N → ℝ),
    shell455 P b z α M C R T →
    C = (fun s => -(Real.log (b*(P.weight s * Real.exp (-2*α))/m))/2) →
    ∀ (x : P.Assign b) (y : Raw337 V₀),
    let f := ev331 U₀ τ (fun o => τ (lift209 χ o) * z o)
    let U := L x
    (∀ j, R 0 j = ‖f (U.r j)‖) → (∀ j, R 1 j = ‖f (U.s j)‖) →
    (∀ j, T j = ‖f (U.t j)‖) →
    pair x = twist337 (e₀ 0 0 * ↑(U.r 0)) (e₀ 1 0 * ↑(U.s 0)) y →
    ‖block341 (f D) (map337 f y)‖ < 1 →
    let g := (m:ℝ)*value338 (f D) (map337 f y)/2 +
        (Fintype.card (Fin 2) : ℝ)*(1+Real.log (Nat.card (P.Assign b)))
    0 ≤ g ∧ (∑ᶠ l, ‖original300 (recode290 Y.trial (route290 P b)) U₀ Q τ
      (fun o => τ (lift209 χ o) * z o) x l‖^2) ≤ Real.exp (2*g) := by
  intro D pair W' hq χ hχ α M C R T hz hC x y f U hr' hs' ht' he hi
  subst C
  let C := fun s => -(Real.log (b*(P.weight s * Real.exp (-2*α))/m))/2
  have h0 := (normalize384 P b α χ hχ τ z M C R T hz 0 U.r U.t hr' ht').1
  have h1 := (normalize384 P b α χ hχ τ z M C R T hz 1 U.s U.t hs' ht').1
  have q0 := common462 P b Y n m hm hb L x₀ hsame Q hq
  have q1 := q0 α χ hχ τ z (shift384 P b C R T) M (fun _ _ => rfl) hz
  have q2 := q1 x (e₀ 0 0 * ↑(U.r 0)) (e₀ 1 0 * ↑(U.s 0)) y
  have q3 := q2 he
  have q4 := q3 h0
  have q5 := q4 h1
  have q6 := q5 hi
  exact q6

def witness463 (n B : ℕ) (x₀ : P.Assign b)
    (Q : P.Assign b → (Fin 2 → Fin (Nat.card (P.Assign b))) → V₀) : Prop :=
  let Y := fun x => pair382 P b (P.rig ι 1 H true b) f₀ n D₀ x (L₀ x)
  let G := diff331 (F:=F) U₀ • matrix382 (Y x₀).x
  ∀ (σ : F →+* ℂ) (v : Option (Var (P.Assign b) P.Term) → ℂ) x a,
    original300 Y₀ U₀ Q σ v x a =
        (∏ s : Fin 2, PowerPrice.mark (send290 (route290 P b) (v ∘ some)) s (a s)) *
        hermiteR B (ev331 U₀ σ v ∘ line382 (Y x)) (G.map (ev331 U₀ σ v))
          (index250 (X:=P.Assign b) a)

def cost463 (n B : ℕ) (x : P.Assign b) :=
  let y := inner460 P b ι H n x (L₀ x)
  (B:ℝ) * value338 (z none) (map337 σ₀ y) / 2 +
    (Fintype.card (Fin 2) : ℝ)*(1+Real.log (Nat.card (P.Assign b)))

omit [NumberField K] [IsGalois ℚ K] [Fintype X] [Nonempty X] in
theorem decouple463 (n : ℕ) (x : P.Assign b) (U : Data382 V₀ N) :
    pair382 P b (P.rig ι 1 H true b) f₀ n D₀ x U =
      twist337 (e₀ 0 0 * ↑(U.r 0)) (e₀ 1 0 * ↑(U.s 0)) (inner460 P b ι H n x U) := by
  rw [pair382,final381,inner460]

theorem point463 (n B : ℕ) (hB : 0 < B) (hb : 0 < b) (x₀ x : P.Assign b)
    (Q : P.Assign b → (Fin 2 → Fin (Nat.card (P.Assign b))) → V₀)
    (hq : witness463 P b ι W H φ n B x₀ Q)
    (hw : w^(2*(m+1)) = 1)
    (hv : InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι))
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J) (hd : ∀ s, (P.win s).d = 1)
    (hr : r < 1) (h : sizes458 τ W R T r) (hW : reality459 τ W)
    (hz : shell455 P b z α M C R T)
    (hC : C = fun i => -(Real.log (b*(P.weight i * Real.exp (-2*α))/B))/2)
    {ε δ : ℝ} (hg : good450 m n (z none) (τ w) ε δ
      (tail455 P b τ z x 0 W.r) (tail455 P b τ z x 1 W.s)
      (List.ofFn (rows458 P b τ z ι W hr h hz x))) :
    let g := cost463 P b τ z ι W w i k p H φ n B x
    0 ≤ g ∧ (∑ᶠ l, ‖original300 Y₀ U₀ Q τ Z₀ x l‖^2) ≤ Real.exp (2*g) := by
  let U := L₀ x
  let χ := phase452 P b w i k p
  have hχ := torsion452 P b w i k p hw
  have inside := inside461 P b τ z ι W w i k p H φ n x hw hv hp hd hr h hW hz hg
  have hr' (j) : R 0 j = ‖σ₀ (U.r j)‖ := by
    change R 0 j = ‖σ₀ (MvPolynomial.C (W.r j : F))‖
    rw [ev331,MvPolynomial.eval₂Hom_C,h.left]
  have hs' (j) : R 1 j = ‖σ₀ (U.s j)‖ := by
    change R 1 j = ‖σ₀ (MvPolynomial.C (W.s j : F))‖
    rw [ev331,MvPolynomial.eval₂Hom_C,h.right]
  have ht' (j) : T j = ‖σ₀ (U.t j)‖ := by
    change T j = ‖σ₀ (MvPolynomial.C (W.t j : F))‖
    rw [ev331,MvPolynomial.eval₂Hom_C,h.pulse]
  have hpair := decouple463 P b ι H n x U
  have hD : σ₀ D₀ = z none := (dummy455 P b τ z hz χ).1
  dsimp only [cost463]
  rw [← hD]
  exact bridge463 P b τ z (P.rig ι 1 H true b) n B hB hb L₀ x₀
    (shared444 P b (mirror446 ι φ) W x₀) Q hq χ hχ α M C R T hz hC x
    (inner460 P b ι H n x U) hr' hs' ht' hpair inside


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bridge463
#print axioms Erdos366.Skeleton.Neutral.witness463
#print axioms Erdos366.Skeleton.Neutral.cost463
#print axioms Erdos366.Skeleton.Neutral.decouple463
#print axioms Erdos366.Skeleton.Neutral.point463
