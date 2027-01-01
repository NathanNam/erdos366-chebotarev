import SK1117End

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


variable [Algebra ℚ F] (b : ℕ) (Y : ∀ a, X → D a → MvPolynomial (Option (Layout1106 D N J n)) F)
    (Z : ∀ a, Matrix (D a) (D a) (MvPolynomial (Layout1106 D N J n) F))



def array1118 (u : X) (k : (joint1106 N T r n H hr).gears.idx) : MvPolynomial (Option (Layout1106 D N J n)) F := by
  exact MvPolynomial.rename some (MvPolynomial.rename (aux1106 (D:=D) (n:=n) N) (T.gears.coeff u (pick1117 N T r n H hr k).1)) *
      ∏ a : Λ, block1115 (marker1117 (D:=D) (J:=J) N n a) b (Y a u) (Z a) ((pick1117 N T r n H hr k).2 a)

theorem restore1118 [∀ a, DecidableEq (D a)]
    (h : ∀ a u i, atOne (Y a u i) = chain1101 (path1106 (D:=D) (J:=J) (n:=n) N ⟨a,i⟩) (r a i) u) (u : X) :
    Erdos366.Prices.Cut.atOne (array1118 N T r n H hr b Y Z u) = (joint1106 N T r n H hr).gears.coeff u := by
  funext k
  change atOne (array1118 N T r n H hr b Y Z u k) = _
  rw [array1118,map_mul,coefficient1117]
  have haux (Q : MvPolynomial (Layout1106 D N J n) F) : atOne (rename some Q) = Q := padSpecialize226 Q
  rw [haux]
  apply congrArg (_ * ·)
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro a _
  exact recover1115 (marker1117 (D:=D) (J:=J) N n a) b (Y a u) (Z a)
    ((pick1117 N T r n H hr k).2 a) _ (h a u)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.array1118
#print axioms Erdos366.Skeleton.Neutral.restore1118
