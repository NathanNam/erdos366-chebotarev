import SK433End
import SK432End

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


open Erdos366.Prices.Cut Gauss PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J : Type} [Field K] {A : Env X} {N : ℕ}
  (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
  {F B : Type} [Field F] [Field B]
local notation "ν[" a "]" => Var (P.Assign a) P.Term
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
set_option maxHeartbeats 11000000
set_option maxRecDepth 14000


variable (κ M : ℝ) (C : Fin 2 → ℝ) (R : Fin 2 → Fin (N+1) → ℝ)
    (T : Fin N → ℝ) (H α ε : ℝ)

theorem path434 (v : AbsoluteValue B ℝ) (σ : F →+* B) (z : Option (Var (P.Assign b) P.Term) → B)
    (hz : ∀ o : Option (Var (P.Assign b) P.Term), v (z o) = Real.exp (-(grid418 P κ M C R T H b α ε o)))
    (u : Fin N → V₀) (hu : ∀ j, v ((ev331 (noise298 P b) σ z) (u j)) = 1)
    (i : Fin 2) (t : P.Term i) :
    v (path430 P b f₀ (ev331 (noise298 P b) σ z) u i t) =
      Real.exp (-(P.score 1 H 0 (beta433 κ C R T) i t / b)) := by
  obtain ⟨j,a⟩ := t
  let e := edge333 P b f₀ i
  have he := (products410 e v (ev331 (noise298 P b) σ z) u hu j).2
  have hr := radius433 P b κ M C R T H α ε v i (ev331 (noise298 P b) σ z) e
    (fun k => (congrArg v (pulseEval396 P b σ z i k)).trans (hz _)) j
  cases a with
  | none =>
    change v ((ev331 (noise298 P b) σ z) (prefix407 e u j * 1)) = _
    rw [mul_one,he]
    exact hr
  | some a =>
    have hn := noise398 P H b α ε κ M C R T v z hz
    change v ((ev331 (noise298 P b) σ z) (prefix407 e u j *
      f₀ (MvPolynomial.X (.inl ⟨i,j,some a⟩)))) = _
    rw [map_mul,map_mul,he,insert331,MvPolynomial.eval₂Hom_X',Function.comp_apply,
      hn _ (mem432 P b i j a),mul_one]
    exact hr
theorem solve434 (v : AbsoluteValue B ℝ) (σ : F →+* B) (z : Option (Var (P.Assign b) P.Term) → B)
    (Y : Rig F (P.Assign b) P.Term)
    (n : ℕ) (d : F) (V : P.Assign b → Data382 V₀ N) (x₀ : P.Assign b)
    (h : ∀ x, fixed417 P b d (V x))
    (hs : shared431 P b V x₀) (hl : local431 P b V)
    (hv : IsNonarchimedean v)
    {q : ℝ} (hq : 1 ≤ q) (hd : v (σ d) ≤ q)
    (hz : ∀ o : Option (Var (P.Assign b) P.Term), v (z o) = Real.exp (-(grid418 P κ M C R T H b α ε o))) :
    let D : V₀ := MvPolynomial.X (Sum.inl none)
    let e := edge333 P b f₀
    (∀ i j, (ev331 (noise298 P b) σ z) (e i j) ≠ 0 ∧ max 1 (v ((ev331 (noise298 P b) σ z) D))*v ((ev331 (noise298 P b) σ z) (e i j))*q^11 < 1) →
    ∃ (y : ∀ i, P.Term i → B) (U : Fin 2 → Fin N → 𝓞 K → Seed b → B),
      (∀ i t, v (y i t) = Real.exp (-(P.score 1 H 0 (beta433 κ C R T) i t / b))) ∧
      ∀ i, (∀ x, (ev331 (noise298 P b) σ z) (output417 P b Y n V i x) =
        Y.signal σ y i x +
        ∑ j, y i (j.succ,some (P.core i)) *
          U i j (slot430 P b (partner431 i) j x).1 (slot430 P b (partner431 i) j x).2) ∧
      ∀ j x, v (U i j (slot430 P b (partner431 i) j x).1
        (slot430 P b (partner431 i) j x).2) < 1 := by
  intro D e he
  obtain ⟨u,U,hu,ha⟩ := pair432 P b Y n d V x₀ h hs hl v hv σ z hq hd
    (noise398 P H b α ε κ M C R T v z hz) he
  exact ⟨path430 P b f₀ (ev331 (noise298 P b) σ z) u,U,path434 P b κ M C R T H α ε v σ z hz u hu,ha⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.path434
#print axioms Erdos366.Skeleton.Neutral.solve434
