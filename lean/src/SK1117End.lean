import SK1115End
import SK1116End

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


open Gauss MvPolynomial Erdos366.Hermite
set_option maxHeartbeats 2400000
set_option maxRecDepth 65000
variable {Λ X F J : Type} [Field F] [Fintype Λ] {D : Λ → Type} [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (T : Trial F J X)
    (r : ∀ a, D a → Fin (N a+1) → X → F) (n : ℕ) (H : ℝ)
    (hr : ∀ a i k u, IsIntegral ℤ (r a i k u))
local notation "ν₀" => Layout1106 D N J n
local notation "T₀" => joint1106 N T r n H hr

def pick1117 : (T₀).gears.idx ≃ T.gears.idx × (∀ a, D a → Fin (n+1)) where
  toFun k := (fun i => k (.inl i),fun a i => k (.inr ⟨a,i⟩))
  invFun k := fun s => match s with
    | .inl i => k.1 i
    | .inr e => k.2 e.1 e.2
  left_inv k := by
    funext s
    cases s <;> rfl
  right_inv k := rfl

def marker1117 (a : Λ) (i : D a) (j : Fin (n+1)) : ν₀ :=
  mark1106 N ⟨a,i⟩ j

theorem coefficient1117 (u : X) (k : (T₀).gears.idx) :
    let l := pick1117 N T r n H hr k
    (T₀).gears.coeff u k =
      rename (aux1106 N) (T.gears.coeff u l.1) *
        ∏ a, ∏ i, mark1115 (marker1117 (J:=J) N n a) (l.2 a) i *
          chain1101 (path1106 N ⟨a,i⟩) (r a i) u ^ (l.2 a i).val := by
  intro l
  unfold joint1106 at *
  rw [splitCoeff1116,embedCoeff1116]
  congr 1
  exact Fintype.prod_sigma (fun e : Σ a, D a =>
    mark1115 (marker1117 (J:=J) N n e.1) (l.2 e.1) e.2 *
      chain1101 (path1106 N e) (r e.1 e.2) u ^ (l.2 e.1 e.2).val)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pick1117
#print axioms Erdos366.Skeleton.Neutral.marker1117
#print axioms Erdos366.Skeleton.Neutral.coefficient1117
