import SK654End
import B57Signals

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


open Matrix Erdos366.Change Erdos366.Hermite
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "H" => Matrix ι ι ℂ

set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

open Finset
open scoped BigOperators
variable {N : ℕ} {ω : ℂ}

open Erdos366.Change Erdos366.Noise Erdos366.Chain
variable {K : Type} {bs : List (Erdos366.Chain.Link K ι)} {e : ι → K}

variable [Fintype K] {ρ : K → ℝ} {z : K → ℂ}

def score655 (s : Erdos366.Change.Stage ι) := Q s.X s.W

def average655 (ω : ℂ) (N : ℕ) (w : ι → ℂ) (z : K → ℂ)
    (ds : List (Erdos366.Change.Node (K → ℂ) ι)) :=
  𝔼 p : Fin ds.length → Fin N, score655 (roll645 ω w z ds p)

theorem head655 (a : ℕ → ι → ℂ) (hz : z ∈ torus ρ) (w : ι → ℂ) (e : ι → K)
    (bs : List (Erdos366.Chain.Link K ι)) :
    score655 (Erdos366.Change.target w (circuit ρ a bs) (rotateRow ρ e) z) =
      score655 (Erdos366.Change.run w z (circuit ρ a bs)) := by
  have hu (d) (hd : d ∈ circuit ρ a bs) : (d.rot z)ᴴ * d.rot z = 1 := by
    obtain ⟨j,hj⟩ := circuit_rows ρ a bs d hd
    rw [hj]
    exact row_torus ρ j hz
  have hg := (boundary_run w hu).1
  exact (Erdos366.Change.rotate hg.1 hg.2 (row_torus ρ e hz)
    (Erdos366.Change.run w z (circuit ρ a bs)).W).2.2

theorem transfer655 (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (hw : IsPrimitiveRoot ω N) (hn : 0 < N) (hz : z ∈ torus ρ)
    (T : H) (μ a : ℕ → ι → ℂ) (u : ι → ℂ) :
    (𝔼 p : Fin bs.length → Fin N, score655
      (Erdos366.Head.state ρ T bs e μ (phase653 hb ω p * z) a u)) =
    average655 ω N (T *ᵥ u) z (circuit ρ (a-μ) bs) := by
  let hlen := length654 ρ (a-μ) bs
  let φ := Equiv.arrowCongr (finCongr hlen) (Equiv.refl (Fin N))
  symm
  unfold average655
  refine Fintype.expect_equiv φ _ _ (fun p => ?_)
  have hy := exact654 ρ (a-μ) hb hw hn hz p
  have hp : phase653 hb ω (φ p) = grid654 ρ (a-μ) hb ω p := rfl
  rw [hp,Erdos366.Head.state,head655 _ hy.2.2.1,hy.2.2.2]

theorem input655 {A : Type} (x : A → ℕ → ι → ℂ) (μ : ℕ → ι → ℂ)
    (key : ℕ → ι → K) (hk : ∀ j, Function.Injective (key j))
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (hw : IsPrimitiveRoot ω N) (hn : 0 < N) (hz : z ∈ torus ρ)
    (s : A) (T : H) (b : ι → K) (y : K → ℂ) :
    (𝔼 p : Fin bs.length → Fin N, score655
      (Erdos366.Head.state ρ T bs e μ (phase653 hb ω p * z)
        (fun j => x s j + y ∘ key j) (y ∘ b))) =
    average655 ω N (T *ᵥ (y ∘ b)) z
      (loadNodes (nodes (family ρ (Erdos366.Head.signals x μ key hk bs) s)) y) := by
  rw [Erdos366.Head.signal_nodes,transfer655 hb hw hn hz]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.score655
#print axioms Erdos366.Skeleton.Neutral.average655
#print axioms Erdos366.Skeleton.Neutral.head655
#print axioms Erdos366.Skeleton.Neutral.transfer655
#print axioms Erdos366.Skeleton.Neutral.input655
