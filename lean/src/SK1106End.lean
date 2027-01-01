import SK1105End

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


open Gauss Finset Real PowerPrice
set_option maxHeartbeats 1250000
set_option maxRecDepth 44000

abbrev Mark1106 {Λ : Type} (D : Λ → Type) (n : ℕ) := (Σ a, D a) × Fin (n+1)
abbrev Layout1106 {Λ : Type} (D : Λ → Type) (N : Λ → ℕ) (J : Type) (n : ℕ) :=
  raw1076 D N J (Mark1106 D n)

variable {Λ X K B J : Type} {D : Λ → Type} [Field K] [Field B] (N : Λ → ℕ) {n : ℕ}

def aux1106 (j : J) : Layout1106 D N J n := .inl (.inr j)

def path1106 (e : Σ a, D a) : Fin (N e.1+1) → Layout1106 D N J n :=
  Fin.cases (place1076 e.1 (.inl e.2)) (fun k => place1076 e.1 (.inr (k,e.2)))

def mark1106 (e : Σ a, D a) (k : Fin (n+1)) : Layout1106 D N J n := .inr (e,k)

def fee1106 (m : (Σ a, D a) → ℝ) (α b : ℝ) (r : Mark1106 D n) :=
  pen (m r.1 * exp (-2*α)) b r.2.val

variable [Fintype Λ] [∀ a, Fintype (D a)] (T : Trial K J X)
    (r : ∀ a, D a → Fin (N a+1) → X → K) (hr : ∀ a i k u, IsIntegral ℤ (r a i k u))

def joint1106 (n : ℕ) (H : ℝ) (hr' : ∀ a i k u, IsIntegral ℤ (r a i k u)) :
    Trial K (Layout1106 D N J n) X :=
  append1104 (embed1105 T (aux1106 N))
    (actual1102 T.env T.tap (fun e : Σ a, D a => N e.1) (path1106 N)
      (fun e => r e.1 e.2) (mark1106 N) H (fun _ _ => T.sep _ _)
      (fun e => hr' e.1 e.2))

include hr in
theorem dimension1106 (H : ℝ) (n : ℕ) :
    (joint1106 N T r n H hr).dim =
      T.dim + Fintype.card (Σ a, D a) * Real.log (n+1) := by
  rw [joint1106,appendDim1104]
  change T.dim + (∑ _ : Σ a, D a, Real.log (Nat.card (Fin (n+1)))) = _
  simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Mark1106
#print axioms Erdos366.Skeleton.Neutral.Layout1106
#print axioms Erdos366.Skeleton.Neutral.aux1106
#print axioms Erdos366.Skeleton.Neutral.path1106
#print axioms Erdos366.Skeleton.Neutral.mark1106
#print axioms Erdos366.Skeleton.Neutral.fee1106
#print axioms Erdos366.Skeleton.Neutral.joint1106
#print axioms Erdos366.Skeleton.Neutral.dimension1106
