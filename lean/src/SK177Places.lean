import SK175Selected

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

open Finset WindowPrice
def fibres177 (K : Type) [Field K] [NumberField K] (Q : Finset Nat.Primes) : Finset (FinPlace K) :=
  Q.biUnion fun p => Finset.univ.image (fun v : PPlace K p.val => v.val)

omit [IsGalois ℚ E] in
theorem sumFibres177 (Q : Finset Nat.Primes) (f : FinPlace E → ℝ) :
    ∑ v ∈ fibres177 E Q, f v = ∑ p ∈ Q, ∑ v : PPlace E p.val, f v.val := by
  unfold fibres177
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_image ?_
    exact fun _ _ _ _ he => Subtype.ext he
  · intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    obtain ⟨b,_,hb⟩ := mem_image.mp hv'
    exact hpq (Subtype.ext (a.property.symm.trans (hb ▸ b.property : a.val.resPrime.val = q.val)))

variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
omit [IsGalois ℚ E] in
theorem net177 (sys : WindowPrice.System E) (v : FinPlace E)
    (X Y : Test E (first d a).env) :
    let r := first d a
    Calibration.net r sys.C X - Calibration.net r (sys.W v a.κ₀) Y =
      (sys.C.cost X - (sys.W v a.κ₀).cost Y) / normalizer r := by
  have hb : (first d a).background.Taps := backgroundTaps89 d a (onX d)
  dsimp only [Calibration.net]
  rw [sys.taps v a.pos hb]
  ring

omit [IsGalois ℚ E] in
theorem norm177 : 0 < normalizer (first d a) := by
  let r := first d a
  exact mul_pos (mul_pos (Nat.cast_pos.mpr r.many) (batch_pos G)) r.out.mass_pos

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fibres177
#print axioms Erdos366.Skeleton.Neutral.sumFibres177
#print axioms Erdos366.Skeleton.Neutral.net177
#print axioms Erdos366.Skeleton.Neutral.norm177
