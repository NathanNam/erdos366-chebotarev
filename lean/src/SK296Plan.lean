import SK296Sign
import SK295End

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


open Finset
open scoped BigOperators
local notation "size[" n "]" => 2*((n:ℕ)+1)
set_option maxHeartbeats 6900000

/-- The signal x,y may include a subtraction of the chosen centers.
The two arbitrary unit noises are rotated by separate signs. -/
structure Row296 where
  x : ℂ
  y : ℂ
  a : ℂ
  b : ℂ
  c : ℂ
  z : ℂ
  t : ℂ
  α : ℂ
  β : ℂ
  hc : ‖c‖ < 1
  hz : ‖z‖ = 1
  ht : ‖t‖ = 1
  hα : ‖α‖ = 1
  hβ : ‖β‖ = 1

def link296 (i j : Fin 2) (d : Row296) : Link295 where
  c := d.c
  h := perturb296 (d.a*d.x) (d.a*d.z) i
  k := perturb296 (d.b*d.y) (d.b*d.t) j
  a := d.α
  b := d.β
  hc := d.hc
  ha := d.hα
  hb := d.hβ

def energy296 (d : Row296) : ℝ :=
  (‖d.a‖^2*‖d.x‖^2 + ‖d.b‖^2*‖d.y‖^2 - 2*((d.c*d.a*d.b)*d.x*d.y).re) +
    (‖d.a‖^2 + ‖d.b‖^2)

def total296 (ds : List Row296) := (ds.map energy296).sum

theorem row296 (d : Row296) :
    (𝔼 i, 𝔼 j, toll295 (link296 i j d)) = energy296 d :=
  trace296 _ _ _ _ _ _ _ d.hz d.ht

/-- The signs need only be independent across the two columns.
Reusing them at every node is permitted. -/
theorem cost296 (ds : List Row296) :
    (𝔼 i, 𝔼 j, charge295 (ds.map (link296 i j))) = total296 ds := by
  induction ds with
  | nil => simp [charge295,total296]
  | cons d ds ih =>
    simp only [List.map_cons,charge295,List.sum_cons,expect_add_distrib]
    exact congrArg₂ (· + ·) (row296 d) ih

def evaluate296 {m : ℕ} {ω : ℂ} (hw : IsPrimitiveRoot ω size[m])
    (s : State294) (ds : List Row296) : ℝ :=
  𝔼 i, 𝔼 j, 𝔼 p, value294 (run295 hw s (ds.map (link296 i j)) p)

theorem average296 (N : ℕ) {r ε : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (ω : ℂ) (hw : IsPrimitiveRoot ω size[n])
      (s : State294) (ds : List Row296), ds.length ≤ N → (∀ d ∈ ds, ‖d.c‖ ≤ r) →
      evaluate296 hw s ds ≤ (1+ε) * (value294 s + total296 ds) := by
  filter_upwards [uniform295 N hr₀ hr he] with n hn
  intro ω hw s ds hlen hd
  unfold evaluate296
  rw [← cost296 ds]
  have ht (i j : Fin 2) : ∀ d ∈ ds.map (link296 i j), ‖d.c‖ ≤ r := by
    intro d h
    obtain ⟨d',hd',rfl⟩ := List.mem_map.mp h
    exact hd d' hd'
  have h := expect_le_expect (s:=univ) (fun i _ => expect_le_expect (s:=univ) fun j _ =>
    hn ω hw s (ds.map (link296 i j)) (by simpa using hlen) (ht i j))
  simpa only [← mul_expect,expect_add_distrib,Fintype.expect_const] using h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Row296
#print axioms Erdos366.Skeleton.Neutral.link296
#print axioms Erdos366.Skeleton.Neutral.energy296
#print axioms Erdos366.Skeleton.Neutral.total296
#print axioms Erdos366.Skeleton.Neutral.row296
#print axioms Erdos366.Skeleton.Neutral.cost296
#print axioms Erdos366.Skeleton.Neutral.evaluate296
#print axioms Erdos366.Skeleton.Neutral.average296
