import SK1492Taps
import SK1492Slot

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


open scoped BigOperators
open Finset WindowPrice Profile Gauss ScaledModel Erdos366.Chain Erdos366.Register Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 5400000
set_option maxRecDepth 32000
variable {K X : Type} [Field K] [NumberField K] {A : Env X}

variable [Fintype X] [Nonempty X] (R : Rows X)
  (a : List (Tap1162 R.env)) (b : List (Tap K R.env × ℝ))
  {m : ℕ} (r : Fin m → Slot1492 K R.env)
  (k : ℝ)

def table1492 : Test1162 K where
  X := X
  rows := R
  body := [(0,id)]
  sep := fun _ _ h => h (0,id) (List.mem_singleton.mpr rfl)
  taps := a
  m := m
  w i := (r i).w
  band i := (r i).B
  h i := (r i).top k
  level := 0

def lattice1492 : List (Exact1162 (table1492 R a r k)) :=
  b.map fun t => {
    rank := Module.finrank ℤ (𝓞 K)
    c := t.1.cut
    h := t.2
    x := coords1492 t.1
    typed := coordsTyped1492 t.1 }

def cmds1492 := ∑ i, (r i).cmd k

variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (g : Factor)

theorem rawTable1492 (δ : Fin m → ℝ) :
    raw1439 L (table1492 R a r k) (lattice1492 R a b r k) 0 δ (rev1492 g) =
      (short1492 a L g ⊔ long1492 b L g) ⊔
      univ.sup (fun i => (r i).w.read L ((r i).B.scale (rev1492 g).val
        (rev1492 g).property) (g.val * (r i).top k) ((r i).w.slope v κ + δ i)) := by
  simp only [raw1439,lattice1492,table1492,rev1492,short1492,long1492,
    List.map_map,Function.comp_def,List.map_cons,List.map_nil,sub_zero,div_inv_eq_mul,inv_inv,
    up_zero,smul_zero,mul_comm _ g.val]
  have ht (t u s : Read L.series (fun _ => R.env)) :
      [(Read.tap 0 (fun _ => id) : Read L.series (fun _ => R.env))].toFinset.sup id ⊔
        t ⊔ u ⊔ s = t ⊔ u ⊔ s := by simp
  exact ht _ _ _

theorem cmdsRead1492 :
    (rescale1492 g (cmds1492 R r k)).read L =
      univ.sup (fun i => (r i).w.read L ((r i).B.scale (rev1492 g).val
        (rev1492 g).property) (g.val * (r i).top k) ((r i).w.slope v κ + 0)) := by
  simp only [cmds1492,map_sum,Test.read_sum,add_zero]
  exact sup_congr rfl fun i _ => Test.read_win L (r i).w
    ((r i).B.scale (rev1492 g).val (rev1492 g).property) _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.table1492
#print axioms Erdos366.Skeleton.Neutral.lattice1492
#print axioms Erdos366.Skeleton.Neutral.cmds1492
#print axioms Erdos366.Skeleton.Neutral.rawTable1492
#print axioms Erdos366.Skeleton.Neutral.cmdsRead1492
