import SK296Plan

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

open Matrix
def gram296 (d : Row296) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![star d.a*d.a,0;0,star d.b*d.b]

def cross296 (d : Row296) := swap292 (d.c*d.a*d.b)

def matrix296 (d : Row296) : ℝ :=
  let w := ![d.x,d.y]
  ((star w ⬝ᵥ (gram296 d *ᵥ w)).re -
    (w ⬝ᵥ (cross296 d *ᵥ w)).re + (gram296 d).trace.re)/2

theorem matrixCost296 (d : Row296) : energy296 d = 2*matrix296 d := by
  have hh : star ![d.x,d.y] ⬝ᵥ (gram296 d *ᵥ ![d.x,d.y]) =
      star d.a*d.a*(star d.x*d.x) + star d.b*d.b*(star d.y*d.y) := by
    simp [gram296,dotProduct,Fin.sum_univ_two]
    ring
  have hk : ![d.x,d.y] ⬝ᵥ (cross296 d *ᵥ ![d.x,d.y]) =
      d.c*d.a*d.b*d.x*d.y + d.c*d.a*d.b*d.x*d.y := by
    simp [cross296,swap292,dotProduct,Fin.sum_univ_two]
    ring
  have ht : (gram296 d).trace = star d.a*d.a+star d.b*d.b := by
    simp [gram296,Matrix.trace,Fin.sum_univ_two]
  unfold matrix296 energy296
  dsimp only
  rw [hh,hk,ht,Complex.star_def]
  simp only [Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,
    Complex.add_re,Complex.ofReal_re]
  ring

def tail296 (u v : ℂ) : State294 := ⟨0,u,v,by simp⟩

theorem tailValue296 (u v : ℂ) : value294 (tail296 u v) = ‖u‖^2 + ‖v‖^2 := by
  change Erdos366.Change.Q (swap292 0) ![u,v] = _
  rw [swap292,pairQ241 _ _ _ (by simp)]
  simp

/-- Sum of the actual two-column Hermitian and symmetric expressions
with trace, in the normalization B of the cascade. -/
theorem pairedMean296 (N : ℕ) {r ε : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (ω : ℂ) (hw : IsPrimitiveRoot ω size[n])
      (u v : ℂ) (ds : List Row296), ds.length ≤ N → (∀ d ∈ ds, ‖d.c‖ ≤ r) →
      evaluate296 hw (tail296 u v) ds / 2 ≤
        (1+ε) * ((‖u‖^2+‖v‖^2)/2 + (ds.map matrix296).sum) := by
  filter_upwards [average296 N hr₀ hr he] with m hm
  intro ω hw u v ds hlen hd
  have ht : total296 ds = 2*(ds.map matrix296).sum := by
    induction ds with
    | nil => simp [total296]
    | cons d ds ih =>
      rw [total296,List.map_cons,List.sum_cons,matrixCost296,List.map_cons,List.sum_cons,mul_add]
      exact congrArg (_ + ·) (ih (Nat.le_of_succ_le hlen)
        (fun d' hh => hd d' (List.mem_cons_of_mem _ hh)))
  have h := hm ω hw (tail296 u v) ds hlen hd
  rw [tailValue296,ht] at h
  linarith only [h]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gram296
#print axioms Erdos366.Skeleton.Neutral.cross296
#print axioms Erdos366.Skeleton.Neutral.matrix296
#print axioms Erdos366.Skeleton.Neutral.matrixCost296
#print axioms Erdos366.Skeleton.Neutral.tail296
#print axioms Erdos366.Skeleton.Neutral.tailValue296
#print axioms Erdos366.Skeleton.Neutral.pairedMean296
