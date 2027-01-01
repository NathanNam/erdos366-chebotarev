import SK666End
import SK667End
import SK661End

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
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀

variable [CharZero F] [IsAlgClosed F] [Fintype J] [Fintype I] (ι : K →+* F)

open scoped BigOperators
open Erdos366.Head Erdos366.Noise
variable [DecidableEq I] [Fintype X] [Nonempty X]

abbrev labels668 (I : Type) (m N : ℕ) := (I → Fin 4) × (Fin m → Fin N)

def price668 (φ : K →+* ℂ) (p : D → ℝ) (μ : ℕ → D → ℂ) : ℝ :=
  (∑ i, p i) + 2 * ((signals (signals664 P φ) μ (nodeKey bs e)
    (nodeKey_injective bs e hb) bs).map nodeB).sum

def score668 (H : ℝ) (w η : F) (ρ : I → ℝ) (p : D → ℝ) (μ : ℕ → D → ℂ)
    (j : labels668 I bs.length N) (x : P.Assign b) : ℝ :=
  score655 (measured666 P b hb τ
    (shell659 P b w η j.2 (code662 bs e j.1) τ z) ι H x ρ (tail p) μ)

set_option maxHeartbeats 12500000
set_option maxRecDepth 27000

theorem uniform668 (φ : K →+* ℂ) (p : D → ℝ) (hp : ∀ i, 0 ≤ p i) (μ : ℕ → D → ℂ)
    (hs : ∀ i, (P.win i).cut.J = (P.win i).cut.I) (hd : ∀ i, (P.win i).d = 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
      (σ : L →+* ℂ) (ψ : K →+* L), σ.comp ψ = φ →
      ∀ (w η : L), IsPrimitiveRoot w N → IsPrimitiveRoot η 4 →
      ∀ (b H a m : ℝ) (C : D → ℝ) (R : D → Fin (bs.length+1) → ℝ)
        (T : Fin bs.length → ℝ) (t : Option (Var (P.Assign b) P.Term) → ℂ),
      (∀ o, ‖t o‖ = Real.exp (o.elim (-m) (fun l => shift384 P b C R T l -
        b*sensorF210 P b a l))) →
      letI := Fintype.ofFinite (P.Assign b)
      (𝔼 j : labels668 I bs.length N, 𝔼 x,
        score668 P b hb σ t ψ H w η (radii663 hb C R T) p μ j x) ≤
        price668 P hb φ p μ + ε := by
  filter_upwards [algebraic661 (signals664 P φ) μ p hp hb he] with N hN
  intro L _ _ _ σ ψ hσ w η hw hη b H a m C R T t ht
  subst φ
  let g := score668 (N:=N) P b hb σ t ψ H w η (radii663 hb C R T) p μ
  refine average667 (U:=J → X) (V:=P.Noise → Seed b) g ?_
  intro y
  let u := fun x : J → X => multipliers665 P b hb σ t (x,y)
  have h := hN σ w η hw hη (radii663 hb C R T) (edges663 P b hb σ t)
    (torus663 P b hb σ t ht) u (fun x i => unit665 P b hb σ t ht (x,y) i)
  refine le_trans (le_of_eq ?_) h.le
  refine expect_congr rfl fun x _ => expect_congr rfl fun c _ => expect_congr rfl fun q _ => ?_
  exact congrArg score655 (identify666 P b hb σ t ψ H (x,y) (radii663 hb C R T)
    (tail p) μ hs hd w η q c)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.labels668
#print axioms Erdos366.Skeleton.Neutral.price668
#print axioms Erdos366.Skeleton.Neutral.score668
#print axioms Erdos366.Skeleton.Neutral.uniform668
