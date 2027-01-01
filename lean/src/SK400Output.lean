import SK400Noise
import SK398Live
import SK397End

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


open Erdos366.Prices.Cut Gauss PowerPrice Erdos366.Hermite
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J : Type} [Field K] {A : Env X} {N : ℕ}
  (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
  {F : Type} [Field F] (R : Rig F (P.Assign b) P.Term)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
local notation "Y₀" => recode290 R.trial (route290 P b)
set_option maxHeartbeats 10000000

def controls400 (U : Data382 V₀ N) : Prop :=
  ∀ j, noiseOnly400 U₀ (U.c j) ∧ noiseOnly400 U₀ (U.C j) ∧
       noiseOnly400 U₀ (U.H j) ∧ noiseOnly400 U₀ (U.B j)

theorem output400 {B : Type} [Field B] (n : ℕ) (x : P.Assign b)
    (U : Data382 V₀ N) (hU : controls400 P b U)
    (v : AbsoluteValue B ℝ) (hv : IsNonarchimedean v) (σ : F →+* B)
    (z : Option ν[b] → B) (hσ : ∀ a, v (σ a) ≤ 1)
    (hz : ∀ i ∈ U₀, v (z (some i)) = 1) :
    let D : V₀ := MvPolynomial.X (Sum.inl none)
    let e := edge333 P b f₀
    let φ := ev331 U₀ σ z
    (∀ j, guard393 v (φ D) (φ (e 0 j)) (φ (e 1 j))) →
    let u := pair382 P b R f₀ n D x U
    (∀ i, v (φ (line382 u i)) ≤ 1) ∧
    ∀ i j, v (φ ((diff331 (F:=F) U₀ • matrix382 u.x) i j)) ≤ 1 := by
  intro D e φ hg
  refine chain397 v hv φ n D U.c U.C U.H U.B
    (local333 P b R f₀ x 0) (local333 P b R f₀ x 1) (e 0) (e 1)
    U.r U.s U.t (live398 P b R v hv σ z hσ hz x 0) (live398 P b R v hv σ z hσ hz x 1)
    ?_ (fun _ => unit400 U₀ v σ z hσ _) (fun _ => unit400 U₀ v σ z hσ _)
    (fun _ => unit400 U₀ v σ z hσ _) hg
  intro j
  obtain ⟨hc,hC,hH,hB⟩ := hU j
  have h := noise400 U₀ v hv σ z hσ hz
  exact ⟨h _ hc,h _ hC,h _ hH,h _ hB⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.controls400
#print axioms Erdos366.Skeleton.Neutral.output400
