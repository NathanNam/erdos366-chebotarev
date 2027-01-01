import SK1107End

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
set_option maxHeartbeats 1850000
set_option maxRecDepth 64000
variable {Λ X K B J : Type} {D : Λ → Type} [Field K] [Field B] (N : Λ → ℕ)
    [Fintype Λ] [∀ a, Fintype (D a)] [Finite J] [Finite X]
    (T : Trial K J X)
    (r : ∀ a, D a → Fin (N a+1) → X → K) (hr : ∀ a i k u, IsIntegral ℤ (r a i k u))
    (Q : Arena K B) (p : PriceAt B) (n : ℕ)
    (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ) (S b : ℝ)
    (y : J → ℝ) (m : (Σ a, D a) → ℝ) (α : ℝ)

theorem absorbs1108 {Y : Type} {x : X → Y} {s : Plane}
    (hx : T.tap.Has s x) :
    rest1107 N T Q p n freq t S b y m α + Body.tap _ s x =
      rest1107 N T Q p n freq t S b y m α := by
  rw [rest1107,Trial.body,add_right_comm,Body.tap,← Body.view_sup,sup_eq_left.mpr]
  exact hx.copy_le

include hr in
theorem price1108 (hq : Q.Generic p) (ε : ℝ) :
    (joint1106 N T r n (S^2) hr).price Q p (load1107 N n freq t S b y m α ε) =
      (rest1107 N T Q p n freq t S b y m α +
        ∑ e : Σ a, D a, (cut1086 p.lab (eval1107 N r Q n freq t S b y m α e)
          n (charges m α b ε e)).atSite (up (S^2))).cost T.env := by
  rw [Trial.price,body1107 N T r hr Q p n freq t S b y m α hq]
  rfl

include hr in
theorem original1108 (hq : Q.Generic p) :
    (joint1106 N T r n (S^2) hr).price Q p (load1107 N n freq t S b y m α 0) =
      (rest1107 N T Q p n freq t S b y m α +
        ∑ e : Σ a, D a, (cut1086 p.lab (eval1107 N r Q n freq t S b y m α e)
          n 0).atSite (up (S^2))).cost T.env := by
  have zero : PowerPrice.charges m α b 0 = 0 := by
    funext i k
    simp [PowerPrice.charges]
  rw [price1108 N T r hr Q p n freq t S b y m α hq,zero]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.absorbs1108
#print axioms Erdos366.Skeleton.Neutral.price1108
#print axioms Erdos366.Skeleton.Neutral.original1108
