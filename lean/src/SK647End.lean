import SK645End
import N57Family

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

variable {Z : Type} {r : ℝ} {s : Erdos366.Change.Stage ι}
  {R : Matrix ι ι ℂ}

open Erdos366.Change Erdos366.Noise

theorem fourth647 {α : Type} [Fintype α] [DecidableEq α] (F : (α → ℂ) → ℂ) :
    (𝔼 p : α → Fin 4, (F (fourth ∘ p)).re) = (prodMean fourth F).re := by
  rw [prodMean,mean_real,rmean,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

variable {α : Type} [Fintype α] [DecidableEq α]

theorem noise647 (hw : IsPrimitiveRoot ω N) (L₀ : Matrix ι ι ℂ) (b : ι → α)
    (hb : Function.Injective b) (x : Z) (ds : List (CostNode α Z ι))
    (hu : ∀ D ∈ nodes ds, (D.node.rot x)ᴴ * D.node.rot x = 1)
    (hc : ∀ D ∈ nodes ds, ‖D.node.C‖ ≤ r)
    (hp : 0 ≤ r) (hr : r < 1)
    (k : ℕ) (hk : 0 < k) (hn : 2*k+2 < N) :
    (𝔼 p : α → Fin 4,
      (let y := fourth ∘ p
       let cs := loadNodes (nodes ds) y
       let w := L₀ *ᵥ (y ∘ b)
       𝔼 t : Fin cs.length → Fin N, Q (roll645 ω w x cs t).X (roll645 ω w x cs t).W)) ≤
      (1+loss642 r k)^ds.length * ((L₀ᴴ * L₀).trace + totalCost ds).re := by
  let F := fun y : α → ℂ => star (L₀ *ᵥ (y ∘ b)) ⬝ᵥ (L₀ *ᵥ (y ∘ b))
  let H₀ := fun y : α → ℂ => constants (loadNodes (nodes ds) y)
  have he : (𝔼 p : α → Fin 4, ((F (fourth ∘ p)) + H₀ (fourth ∘ p)).re) =
      ((L₀ᴴ * L₀).trace + totalCost ds).re := by
    rw [fourth647 (fun y => F y + H₀ y),cost_split]
    unfold F H₀
    rw [trace_tail L₀ hb,average_constants]
  rw [← he,mul_expect]
  refine expect_le_expect fun p _ => ?_
  let y := fourth ∘ p
  have hU := load_rot (nodes ds) (P:=fun a => (a x)ᴴ * a x = 1) hu y
  have hC (D) (hd : D ∈ loadNodes (nodes ds) y) : ‖D.C‖ ≤ r := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    exact hc a ha
  have hh := list645 hw (L₀ *ᵥ (y ∘ b)) x (loadNodes (nodes ds) y) hU hC hp hr k hk hn
  have hl : (loadNodes (nodes ds) y).length = ds.length := by simp [loadNodes,nodes]
  rw [Complex.add_re]
  exact hh.trans (le_of_eq (congrArg (fun u : ℕ =>
    (1+loss642 r k)^u*((F y).re+(H₀ y).re)) hl))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fourth647
#print axioms Erdos366.Skeleton.Neutral.noise647
