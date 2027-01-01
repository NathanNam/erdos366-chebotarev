import SK417Controls
import SK415End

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
  {F B : Type} [Field F] [Field B] (R : Rig F (P.Assign b) P.Term)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
set_option maxHeartbeats 11000000
set_option maxRecDepth 14000

theorem pair417 (n : ℕ) (d : F) (V : P.Assign b → Data382 V₀ N)
    (h : ∀ x, fixed417 P b d (V x))
    (v : AbsoluteValue B ℝ) (hv : IsNonarchimedean v)
    (σ : F →+* B) (z : Option ν[b] → B)
    {q : ℝ} (hq : 1 ≤ q) (hd : v (σ d) ≤ q)
    (hz : ∀ i ∈ U₀, v (z (some i)) = 1) :
    let φ := ev331 U₀ σ z
    let D : V₀ := MvPolynomial.X (Sum.inl none)
    let e := edge333 P b f₀
    (∀ i j, φ (e i j) ≠ 0 ∧ max 1 (v (φ D))*v (φ (e i j))*q^11 < 1) →
    ∀ i x, v (φ (output417 P b R n V i x)) ≤ 1 := by
  intro φ D e he i x
  have hu {p : V₀} (hp : cleared416 U₀ d p) : v (φ p) ≤ q :=
    (control416 U₀ v hv σ z hz hp).trans hd
  obtain ⟨ha,hs⟩ := h x
  exact pair415 v hv φ P b R f₀ n D x (V x) hq
    (fun j => hu (ha j).1) (fun j => hu (ha j).2.1)
    (fun j => hu (ha j).2.2.1) (fun j => hu (ha j).2.2.2.1)
    (fun j => hu (hs j).1) (fun j => hu (hs j).2.1)
    (fun j => hu (hs j).2.2.1) (fun j => hu (hs j).2.2.2)
    (fun j => hu (ha j).2.2.2.2.1) (fun j => hu (ha j).2.2.2.2.2)
    (noise417 P b v σ z hz) he i

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pair417
