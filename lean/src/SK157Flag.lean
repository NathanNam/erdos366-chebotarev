import SK157Inverse
import SK157Rows
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)
  (p : Nat.Primes) (v : PPlace E p.val)

/-- The difference forms and scalar rows are unchanged. The symmetric block
is a combination of the plain rows, all at the one depth t none. -/
theorem flagFromPlain (hw : (b.family p v).w = 0) (i : TestIndex d) :
    atDepth (pureBasis d b.rows) (Sum.elim (fun _ => U) (tCoord t))
      (localBasis d b p v i) (localDepth d b t U p v i) := by
  cases e : b.readAt i with
  | inl j =>
    apply atDepth_single _ _ _ _ (.inl j)
    · simp [localDepth,e]
    · intro c
      simp [localBasis,e]
  | inr j =>
    cases j with
    | inr s =>
      apply atDepth_single _ _ _ _ (.inr (.inr s))
      · simp [localDepth,e,tCoord,w]
      · rintro (a | (k | r)) <;> simp [localBasis,e,pureBasis,flag]
    | inl j =>
      let f := (b.family p v).f
      refine ⟨n+1,fun k => .inr (.inl k),fun k =>
        SymStep.entry n j.val k.val (f.i : 𝓞 E) f.j f.k f.l,?_,?_⟩
      · intro k
        simp [localDepth,e,tCoord,w,hw,block]
      · rintro (a | (k | r)) <;> simp [localBasis,e,pureBasis,flag,f]

/-- Reverse the reading permutation and then apply the integral inverse.
No division at a finite place is involved. -/
theorem plainFromFlag (hw : (b.family p v).w = 0) (i : Current d) :
    atDepth (localBasis d b p v) (localDepth d b t U p v)
      (pureBasis d b.rows i) (Sum.elim (fun _ => U) (tCoord t) i) := by
  rcases i with a | (j | s)
  · apply atDepth_single _ _ _ _ (b.readAt.symm (.inl a))
    · simp [localDepth]
    · intro c
      simp [localBasis]
  · let f := (b.family p v).f
    refine ⟨n+1,fun k => b.readAt.symm (.inr (.inl k)),fun k =>
      SymStep.entry n j.val k.val (f.l : 𝓞 E) (-(f.j : 𝓞 E)) (-(f.k : 𝓞 E)) f.i,?_,?_⟩
    · intro k
      simp [localDepth,tCoord,w,hw,block]
    · rintro (a | (k | r))
      · simp [pureBasis,localBasis]
      · simpa [pureBasis,localBasis,flag,f] using (flagInverse (E := E) f n j k).symm
      · simp [pureBasis,localBasis,flag]
  · apply atDepth_single _ _ _ _ (b.readAt.symm (.inr (.inr s)))
    · simp [localDepth,tCoord,w]
    · rintro (a | (k | r)) <;> simp [pureBasis,localBasis,flag]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flagFromPlain
#print axioms Erdos366.Skeleton.Neutral.plainFromFlag
