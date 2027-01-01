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
variable {p : Nat.Primes} {e : ℕ} (v : PPlace E p.val)
  (σ : Fin e ≃ Fontaine.Branch p E)

def onBranches198 (n : ℕ) (Q : Fin e → Quad E)
    (i : (Fin 8 × Fin (n+1)) × Fin e) (j : Fin (n+1)) : E :=
  let a := Q i.2
  powerMatrix n a.a a.b a.c a.d i.1.2 j

omit [NumberField E] [IsGalois ℚ E] in
theorem freeBranches198 (n : ℕ) (Q : Fin e → Quad E)
    (hQ : ∀ j, (Q j).det = 1) :
    Erdos366.Layer.Independent
      (fun i : (Fin 8 × Fin (n+1)) × Fin e => ((i.1.1.val : ℤ), σ i.2))
      (onBranches198 n Q) := by
  intro i
  let T := {j : (Fin 8 × Fin (n+1)) × Fin e //
    ((j.1.1.val:ℤ),σ j.2) = ((i.1.1.val:ℤ),σ i.2)}
  have h₁ (z : T) : z.val.1.1 = i.1.1 :=
    Fin.ext (Int.ofNat_inj.mp (congrArg Prod.fst z.property))
  have h₂ (z : T) : z.val.2 = i.2 := σ.injective (congrArg Prod.snd z.property)
  have hinj : Function.Injective (fun z : T => z.val.1.2) := by
    intro a b h
    exact Subtype.ext (Prod.ext (Prod.ext ((h₁ a).trans (h₁ b).symm) h)
      ((h₂ a).trans (h₂ b).symm))
  let Z := Q i.2
  have hdet : (powerMatrix n Z.a Z.b Z.c Z.d).det ≠ 0 := by
    rw [powerMatrix_det, show Z.a*Z.d-Z.b*Z.c = 1 from hQ i.2,one_pow]
    exact one_ne_zero
  have hl := (Matrix.linearIndependent_rows_of_det_ne_zero hdet).comp _ hinj
  have hw : (fun z : T => onBranches198 n Q z.val) =
      (fun i => powerMatrix n Z.a Z.b Z.c Z.d i) ∘ fun z : T => z.val.1.2 := by
    funext z j
    dsimp only [onBranches198]
    rw [h₂ z]
    rfl
  rw [← hw] at hl
  exact hl

def original198 (x y c d : E) (j : Fin e) : Quad E :=
  let g := Source.pullback v (σ j)
  ⟨g x,g y,g c,g d⟩

def turned198 (f : Fontaine93.Flag) (x y c d : E) (j : Fin e) : Quad E :=
  let a := original198 v σ x y c d j
  Source.inFlag f a.a a.b a.c a.d

theorem origDet198 {x y c d : E} (h : x*d-y*c=1) (j : Fin e) :
    (original198 v σ x y c d j).det = 1 := by
  dsimp only [original198,Quad.det]
  rw [← map_mul, ← map_mul, ← map_sub, h, map_one]

theorem turnDet198 {x y c d : E} (f : Fontaine93.Flag) (h : x*d-y*c=1) (j : Fin e) :
    (turned198 v σ f x y c d j).det = 1 :=
  Source.inFlag_det f (origDet198 v σ h j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.onBranches198
#print axioms Erdos366.Skeleton.Neutral.freeBranches198
#print axioms Erdos366.Skeleton.Neutral.original198
#print axioms Erdos366.Skeleton.Neutral.turned198
#print axioms Erdos366.Skeleton.Neutral.origDet198
#print axioms Erdos366.Skeleton.Neutral.turnDet198
