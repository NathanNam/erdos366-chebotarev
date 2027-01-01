import SK198Rows
import SK198Matrix
import SK198Coker2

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open OAI.NumberTheory.Beal.Jets Global366.SymStep Global366.RealLocal
open Erdos366.Flag Erdos366.HeadBlock
variable {p : Nat.Primes} (v : PPlace E p.val) (t : Test p)
    (x y c z : E) (T : AtPrime p E (Module.finrank ℚ E) n)

theorem exactEntries198 (h : Source.Exact T v t x y c z)
    (l : Fin T.count) (i : Row198 n (Module.finrank ℚ E)) (j : Fin (n+1)) :
    let I := T.rows l
    T.branches i.2
      (onBranches198 n (turned198 v T.branches t.f x y c z) i j) =
      Polynomial.aeval (I.generator i.1.1)
        (powerMatrix n (I.polynomials i.1.1).a (I.polynomials i.1.1).b
          (I.polynomials i.1.1).c (I.polynomials i.1.1).d i.1.2 j) := by
  obtain ⟨ha,hb,hc,hd⟩ := h.2.2 l i.1.1
  let I := T.rows l
  let a := I.generator i.1.1
  let m := I.polynomials i.1.1
  let r := Source.inFlag t.f x y c z
  let g := (atBranch v).symm (T.branches i.2)
  let r' := Source.inFlag t.f (g.symm x) (g.symm y) (g.symm c) (g.symm z)
  have ho : T.branches i.2 = atBranch v g := (Equiv.apply_symm_apply _ _).symm
  change T.branches i.2 (powerMatrix n r'.a r'.b r'.c r'.d i.1.2 j) =
    (Polynomial.aeval a).toRingHom (entry n i.1.2.val j.val m.a m.b m.c m.d)
  rw [ho,entry_map]
  change atPlace p v (g (powerMatrix n r'.a r'.b r'.c r'.d i.1.2 j)) =
    entry n i.1.2.val j.val (Polynomial.aeval a m.a) (Polynomial.aeval a m.b)
      (Polynomial.aeval a m.c) (Polynomial.aeval a m.d)
  have he := invFlag198 t.f g x y c z i.1.2 j
  change g (powerMatrix n r'.a r'.b r'.c r'.d i.1.2 j) = powerMatrix n r.a r.b r.c r.d i.1.2 j at he
  rw [he]
  change Polynomial.aeval a m.a = atPlace p v r.a at ha
  change Polynomial.aeval a m.b = atPlace p v r.b at hb
  change Polynomial.aeval a m.c = atPlace p v r.c at hc
  change Polynomial.aeval a m.d = atPlace p v r.d at hd
  rw [ha,hb,hc,hd]
  exact entry_map (atPlace p v).toRingHom _ _ _ _ _ _ _

theorem originalFree198 (hdet : x*z-y*c=1) :
    Erdos366.Layer.Independent (slots198 T.branches n)
      (onBranches198 n (original198 v T.branches x y c z)) :=
  freeBranches198 T.branches n _ (origDet198 v T.branches hdet)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exactEntries198
#print axioms Erdos366.Skeleton.Neutral.originalFree198
