import SK182Stage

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


open Global366.SymStep OAI.NumberTheory.Beal.Jets Global366.RealLocal

def matrix198 (f : Fontaine93.Flag) (n : ℕ) (E : Type) [Field E] [NumberField E] :=
  powerMatrix n (f.i : 𝓞 E) f.j f.k f.l

omit [IsGalois ℚ E] in
theorem matrixEntry198 (f : Fontaine93.Flag) (i j : Fin (n+1)) :
    (matrix198 f n E i j : E) = powerMatrix n (f.i : E) f.j f.k f.l i j := by
  change (algebraMap (𝓞 E) E) (entry n i.val j.val (f.i : 𝓞 E) f.j f.k f.l) = _
  rw [entry_map]
  simp only [map_intCast]
  rfl

omit [NumberField E] [IsGalois ℚ E] in
theorem mulFlag198 (f : Fontaine93.Flag) (x y c d : E) (n : ℕ) :
    let m := Source.inFlag f x y c d
    powerMatrix n m.a m.b m.c m.d * powerMatrix n (f.i:E) f.j f.k f.l =
      powerMatrix n x y c d := by
  dsimp only [Source.inFlag]
  rw [powerMatrix_mul]
  have h : (f.i:E)*f.l - (f.j:E)*f.k = 1 := f.det_cast
  congr 1
  · linear_combination x * h
  · linear_combination y * h
  · linear_combination c * h
  · linear_combination d * h

omit [IsGalois ℚ E] in
theorem undoFlag198 (f : Fontaine93.Flag) (x y c d : E) (i j : Fin (n+1)) :
    let m := Source.inFlag f x y c d
    powerMatrix n x y c d i j =
      ∑ l, powerMatrix n m.a m.b m.c m.d i l * (matrix198 f n E l j : E) := by
  dsimp only
  simp only [matrixEntry198]
  rw [← mulFlag198 f x y c d n,Matrix.mul_apply]

omit [IsGalois ℚ E] in
theorem invFlag198 (f : Fontaine93.Flag) (g : Gal(E/ℚ)) (x y c d : E) (i j : Fin (n+1)) :
    let m := Source.inFlag f x y c d
    let m' := Source.inFlag f (g.symm x) (g.symm y) (g.symm c) (g.symm d)
    g (powerMatrix n m'.a m'.b m'.c m'.d i j) = powerMatrix n m.a m.b m.c m.d i j := by
  have e (z : E) : g.toRingHom (g.symm z) = z := g.apply_symm_apply z
  dsimp only
  change g.toRingHom _ = _
  simp only [powerMatrix,Matrix.of_apply,entry_map,Source.inFlag,map_sub,map_mul,map_intCast,e]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.matrix198
#print axioms Erdos366.Skeleton.Neutral.matrixEntry198
#print axioms Erdos366.Skeleton.Neutral.mulFlag198
#print axioms Erdos366.Skeleton.Neutral.undoFlag198
#print axioms Erdos366.Skeleton.Neutral.invFlag198
