import SK199Lift
import SK199Ultra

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


open Global366.SymStep Erdos366.Skeleton.ShortRows
variable (T : Family E) (p : Nat.Primes) (v : PPlace E p.val) (σ : Gal(E/ℚ))

def flagPair199 : Quad E :=
  let f := (T p v).f
  ⟨σ (f.i:E),σ (f.j:E),σ (f.k:E),σ (f.l:E)⟩

omit [IsGalois ℚ E] [Fintype S] in
theorem flagEntry199 (i j : Fin (n+1)) :
    let M := flagPair199 T p v σ
    σ (flagAt T n (none : Option S) p v i j) =
      entry n i.val j.val M.a M.b M.c M.d := by
  simp only [flagAt,ite_true]
  exact entry_map σ.toRingHom _ _ _ _ _ _ _

/-- Rank-two bounds on the two flag coefficients of each row. -/
def flagBox199 (s ρ : ℝ) (Q : Quad E) : Prop :=
  let w := (T p v).w * Real.log p.val
  let A := Real.exp (s * min (w/2) (ρ*(w/2)))
  let B := Real.exp (s * min (-w/2) (ρ*(-w/2)))
  v.val.abv Q.a ≤ A ∧ v.val.abv Q.b ≤ B ∧ v.val.abv Q.c ≤ A ∧ v.val.abv Q.d ≤ B

omit [IsGalois ℚ E] [Fintype S] in
theorem flagLift199 (i : Fin (n+1)) {s ρ : ℝ} (hs : 0 ≤ s) (z : E) (U : Quad E)
    (hz : v.val.abv z ≤ 1) (V : Quad E)
    (hv : U = compose199 V (flagPair199 T p v σ)) (hb : flagBox199 T p v s ρ V) :
    ∃ w : Idx n (none : Option S) → E,
      (∀ j, lift199 n z U i j = ∑ k, w k * σ (flagAt T n (none : Option S) p v k j)) ∧
      ∀ k, v.val.abv (w k) ≤ Real.exp
        (s * min (weight T n (none : Option S) p v k) (ρ * weight T n (none : Option S) p v k)) := by
  refine ⟨lift199 n z V i,fun j => ?_,fun k => ?_⟩
  · rw [hv,liftSum199]
    exact Finset.sum_congr rfl fun k _ => congrArg (lift199 n z V i k * ·)
      (flagEntry199 (S := S) T p v σ k j).symm
  change v.val.abv (z * entry n i.val k.val V.a V.b V.c V.d) ≤ _
  rw [map_mul]
  refine (mul_le_of_le_one_left (v.val.abv.nonneg _) hz).trans ?_
  simp only [ShortRows.weight,ite_true]
  exact ultraFlag199 v.val i k hs hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flagPair199
#print axioms Erdos366.Skeleton.Neutral.flagEntry199
#print axioms Erdos366.Skeleton.Neutral.flagBox199
#print axioms Erdos366.Skeleton.Neutral.flagLift199
