import SK571End
import SK567End
import SK540End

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


open Erdos366.Prices.Cut Gauss PowerPrice Asymptotic WindowPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
section original
variable {K X J I F : Type} [Field K] [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype X] {A : Env X} [Fintype J] [Fintype I] {N : ℕ}
    (P : Mux K A J (Fin 2 × I) N) (ι : K →+* F)
    (κ M : ℝ) (C : Fin 2 × I → ℝ) (R : Fin 2 × I → Fin (N+1) → ℝ) (T : Fin N → ℝ)
local notation "A[" k "]" => sub521 P k
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000


open WindowPrice
local notation "ν[" a "]" => Var (P.Assign a) P.Term

theorem all572 {B : Type} [Field B] :
    ∀ᶠ H : ℝ in atTop, ∀ b : ℝ, 0 < b → ∀ α ε : ℝ,
    ∀ (n : ℕ) (d : I → F)
      (V : ∀ k, Mux.Assign A[k] b → Data382 (aux342 A[k] b F) N),
    (∀ k x, fixed417 A[k] b (d k) (V k x)) →
    ∀ (σ : F →+* B) (p : PriceAt B) (t : Option ν[b] → B),
    (∀ o, p.av (t o) = Real.exp (-grid522 P b C R T κ M H α ε o)) → (∀ k, p.av (σ (d k)) ≤ Real.exp (1/b)) →
    ∀ i x, p.av (ev331 (noise298 P b) σ t (line537 P b ι H n V i x)) ≤ 1 := by
  filter_upwards [eventually_all.mpr (fun k => reserve413 (F:=F) (B:=B)
    A[k] κ M 1 (fun i => C (i,k)) (fun i => R (i,k)) T)] with H h
  intro b hb α ε n d V hV σ p t hp hd
  rintro ⟨i,k⟩ x
  let z := t ∘ Option.map (slot522 P k b)
  have hz : ∀ o, p.av (z o) =
      Real.exp (-grid418 A[k] κ M (fun i => C (i,k)) (fun i => R (i,k)) T H b α ε o) := by
    intro o
    rw [restrict522]
    exact hp _
  have he := h k b hb α ε p.av σ z hz
  have hn := noise398 A[k] H b α ε κ M (fun i => C (i,k)) (fun i => R (i,k)) T p.av z hz
  have hq : 1 ≤ Real.exp (1/b) := Real.one_le_exp_iff.mpr (by positivity)
  change p.av (ev331 (noise298 P b) σ t (line537 P b ι H n V (i,k) x)) ≤ 1
  rw [read537]
  exact pair417 A[k] b (Mux.rig A[k] ι 1 H true b) n (d k) (V k) (hV k)
    p.av p.ultra σ z hq (hd k) hn he i (project521 P k b x)


end original
section pull
open PowerPrice WindowPrice Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J D I : Type} [Field K] {A : Env X} {N : ℕ}
    (P : Mux K A J D N) (e : (Fin 2 × I) ≃ D)
set_option maxHeartbeats 4400000
set_option maxRecDepth 17000
local notation "L₀" => shuffle565 P e
local notation "ν₀[" b "]" => Var (P.Assign b) P.Term
local notation "ν₁[" b "]" => Var (Mux.Assign L₀ b) (Mux.Term L₀)


local notation "p₀[" b "]" => rename565 P e b

local notation "A₁[" k "]" => sub521 L₀ k
variable [Fintype D] [Fintype I] [Fintype X] [Fintype J] {F : Type}
    [Field F] [CharZero F] [IsAlgClosed F] (ι : K →+* F)
    (κ M : ℝ) (C : Fin 2 × I → ℝ) (R : Fin 2 × I → Fin (N+1) → ℝ) (T : Fin N → ℝ)


def line572 (b H : ℝ) (n : ℕ) (V : ∀ k, Mux.Assign A₁[k] b → Data382 (aux342 A₁[k] b F) N) (i : D) (x : P.Assign b) : aux342 P b F :=
  lift567 P e b (line537 L₀ b ι H n V (e.symm i) (assign565 P e b x))

variable {B : Type} [Field B]

theorem read572 (b H : ℝ) (n : ℕ) (V : ∀ k, Mux.Assign A₁[k] b → Data382 (aux342 A₁[k] b F) N) (a : Arena F B)
    (w : Option ν₀[b] → ℝ) (i : D) (x : P.Assign b) :
    y404 (unitSet302 (noise298 P b)) (line572 P e ι b H n V) a w i x =
    ev331 (noise298 L₀ b) a.emb (a.x w ∘ Option.map p₀[b])
      (line537 L₀ b ι H n V (e.symm i) (assign565 P e b x)) :=
  eval567 P e b a.emb (a.x w) _

theorem radius572 :
    ∀ᶠ H : ℝ in atTop, ∀ b : ℝ, 0 < b → ∀ α ε : ℝ,
    ∀ (n : ℕ) (d : I → F) (V : ∀ k, Mux.Assign A₁[k] b → Data382 (aux342 A₁[k] b F) N),
    (∀ k x, fixed417 A₁[k] b (d k) (V k x)) →
    ∀ (a : Arena F B) (p : PriceAt B), a.Generic p → (∀ k, p.av (a.emb (d k)) ≤ Real.exp (1/b)) →
    ∀ i x, p.av (y404 (unitSet302 (noise298 P b)) (line572 P e ι b H n V)
      a (grid571 P e b C R T κ M H α ε) i x) ≤ 1 := by
  filter_upwards [all572 (B:=B) L₀ ι κ M C R T] with H h
  intro b hb α ε n d V hV a p hp hd i x
  rw [read572]
  refine h b hb α ε n d V hV a.emb p _ ?_ hd _ _
  intro o
  rw [gridMap571]
  exact hp.av_x _ _
end pull


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.all572
#print axioms Erdos366.Skeleton.Neutral.line572
#print axioms Erdos366.Skeleton.Neutral.read572
#print axioms Erdos366.Skeleton.Neutral.radius572
