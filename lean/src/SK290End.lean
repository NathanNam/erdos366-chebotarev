import SK290Val
import SK290Price
import SK210End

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


open Gauss PowerPrice Finset
open scoped BigOperators
variable {X D K J B F : Type} [Field K] [Field B] [Field F]
    {A : Env X} {N : ℕ} (P : WindowPrice.Mux K A J D N) (b : ℝ)
local notation "ν" => Var (P.Assign b) P.Term
set_option maxHeartbeats 9000000

/-- The slot change preserves marker increments, with no increment on
an edge or on a relative noise coordinate. -/
theorem shift290 (w : ν → ℝ) (q : D → ℕ → ℝ) (t : ℝ) :
    levels290 P b w + t • PowerPrice.extend (P.Assign b) (ι:=P.Term) 0 q =
      levels290 P b (w + t • PowerPrice.extend (P.Assign b) (ι:=P.Term) 0 q) := by
  have pulse (s : D) (j : Fin (N+1)) : pulse290 P b s j = (.inl ⟨s,j,none⟩ : ν) := rfl
  funext i
  rcases i with ⟨s,j,_|l⟩|k
  · cases j using Fin.cases <;> simp [levels290,pulse,PowerPrice.extend]
  · simp [levels290,pulse,PowerPrice.extend]
  · rfl

theorem quiet290 (T α ε : ℝ) (s : D) (j : Fin (N+1)) (l : P.Piece s) :
    levels290 P b (sensorW210 P T b α ε) (.inl ⟨s,j,some l⟩) = 0 := by
  change P.score 1 T 0 0 s (j,some l) / b - P.score 1 T 0 0 s (j,none) / b = 0
  simp [WindowPrice.Mux.score]

attribute [local instance] Cone.costs
variable [Finite X] [Nonempty X] [Finite D] [Finite J]

/-- Exact equality for any trial on the multiplex alphabet, at every
scale, for arbitrary weights, at each good price. -/
theorem equal290 (Y : Trial F ν (P.Assign b)) {a : Arena F B} {p : PriceAt B}
    (hg : Good a p) (w : ν → ℝ) :
    (recode290 Y (route290 P b)).price a p (levels290 P b w) = Y.price a p w := by
  obtain ⟨hf,hr⟩ := both290 P b hg.generic w
  exact price290 Y _ hg _ _ hf hr


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shift290
#print axioms Erdos366.Skeleton.Neutral.quiet290
#print axioms Erdos366.Skeleton.Neutral.equal290
