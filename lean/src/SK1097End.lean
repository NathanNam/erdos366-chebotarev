import SK1095End
import SK1096End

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


open Real Finset
attribute [local instance] Cone.costs
set_option maxHeartbeats 1100000
set_option maxRecDepth 49000

variable {X B K : Type} [Field B] [Field K] [CharZero K] [IsAlgClosed K] {N : ℕ}
    (P : Finset Nat.Primes) (b : ℝ) (σ : K →+* B) (V : Fin (N+1) → B)
    (x : Fin (N+1) → X → K) (w : Fin (N+1) → X → letters996 P b)

def original1097 :=
  input1095 V (fun k y => σ (x k y + symbol996 P b K (w k y)))

variable [Finite X] [Nonempty X] (p : PriceAt B) (A : Env X) (c : Body p.lab X) (I : Sector)

theorem column1097 {d a : ℝ} (h g : Fin (N+1) → ℝ)
    (hc : c.Sep) (hv : p.av (V 0) ≤ exp (-(d/b)))
    (hV : ∀ k : Fin N, p.av (V k.succ) ≤ 1)
    (hx : ∀ k, A.Typed I (x k)) (hw : ∀ k, A.Typed I (w k))
    (hi : ∀ k y, IsIntegral ℤ (x k y))
    (tx : ∀ k, c + Body.tap _ (up (h k)) (x k) = c)
    (tw : ∀ k, c + Body.tap _ (up (g k)) (w k) = c)
    (ax : ∀ k, a ≤ h k) (aw : ∀ k, a ≤ g k) :
    let z := original1097 P b σ V x w
    A.Typed I z ∧ (∀ y, p.av (z y) ≤ exp (-(d/b))) ∧
      ∀ q : Body p.lab X, (c + q + Body.tap _ (up a) z).cost A = (c + q).cost A := by
  intro z
  have eq (u v : X) (ex : ∀ k, x k u = x k v) (ew : ∀ k, w k u = w k v) :
      z u = z v := by
    apply recover1095
    intro k
    simp only [ex k,ew k]
  refine ⟨fun u v e => eq u v (fun k => hx k e) (fun k => hw k e),
    score1095 V _ p hv hV ?_,double1096 A c I x w h g z hc hx hw tx tw ax aw eq⟩
  intro k y
  exact OAI.NumberTheory.Transcendence.Arith.abv_le_one_of_isIntegral p.ultra
    (((hi k y).add (units997 P b K (w k y)).1).map σ.toIntAlgHom)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.original1097
#print axioms Erdos366.Skeleton.Neutral.column1097
