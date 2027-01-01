import SK157End
import SK175Symmetric
import SK199Band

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


open Erdos366.Skeleton.ShortRows
variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)

def blockFlag202 (h : Option S) (i j : Idx n h) : 𝓞 E :=
  flag d b p v (ShortRows.column n h i) (ShortRows.column n h j)

theorem castFlag202 (h : Option S) (i j : Idx n h) :
    (blockFlag202 d b p v h i j : E) = flagAt b.family n h p v i j := by
  cases h with
  | none =>
    simp only [blockFlag202,ShortRows.column,flag,Matrix.of_apply,flagAt,ite_true]
    simp [SymStep.entry, apply_ite]
  | some u => simp [blockFlag202,ShortRows.column,flag,flagAt]

def invBlock202 (h : Option S) (i j : Idx n h) : 𝓞 E :=
  let f := (b.family p v).f
  if h = none then
    SymStep.entry n i.val j.val (f.l : 𝓞 E) (-(f.j : 𝓞 E)) (-(f.k : 𝓞 E)) f.i
  else 1

theorem invFlag202 (h : Option S) (i j : Idx n h) :
    (∑ k, invBlock202 d b p v h i k * blockFlag202 d b p v h k j) =
      if i = j then 1 else 0 := by
  cases h with
  | none =>
    simpa only [invBlock202,ite_true,blockFlag202,ShortRows.column,flag,Matrix.of_apply] using! flagInverse (E := E) (b.family p v).f n i j
  | some u =>
    change (∑ k : Fin 1, invBlock202 d b p v (some u) i k *
      blockFlag202 d b p v (some u) k j) = _
    have eq : i = j := Subsingleton.elim (α := Fin 1) i j
    simp [invBlock202,blockFlag202,flag,ShortRows.column,eq]

theorem invSum202 (h : Option S) (σ : Gal(E/ℚ)) (i j : Idx n h) :
    (∑ k, (invBlock202 d b p v h i k : E) * σ (blockFlag202 d b p v h k j : E)) =
      if i = j then 1 else 0 := by
  have H := congrArg (fun z : 𝓞 E => (z : E)) (invFlag202 d b p v h i j)
  push_cast at H
  convert H using 1
  exact Finset.sum_congr rfl fun k _ => by
    rw [castFlag202,auxFlagFixed]
    exact congrArg ((invBlock202 d b p v h i k : E) * ·) (castFlag202 d b p v h k j).symm
  split <;> simp_all

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.blockFlag202
#print axioms Erdos366.Skeleton.Neutral.castFlag202
#print axioms Erdos366.Skeleton.Neutral.invBlock202
#print axioms Erdos366.Skeleton.Neutral.invFlag202
#print axioms Erdos366.Skeleton.Neutral.invSum202
