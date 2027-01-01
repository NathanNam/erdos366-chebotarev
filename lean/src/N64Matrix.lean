import N64Copies

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {r s t : Type} [Fintype r] [Fintype s] [Fintype t]

/-- The matrix on the frame, using the given representatives, without
requiring them to be homomorphisms separately at each index. -/
def actM (M : Matrix r s R) (i : ι) : V s X i →+ V r X i where
  toFun x j := ∑ k, C.rep (M j k) i * x k
  map_zero' := by ext; simp
  map_add' := by intro a b; ext; simp [mul_add,Finset.sum_add_distrib]

omit [∀ i, Finite (X i)] [Fintype s] in
theorem rep_sum (f : s → R) (d : Finset s) :
    ∀ᶠ i in u, C.rep (∑ j ∈ d, f j) i = ∑ j ∈ d, C.rep (f j) i := by
  classical
  induction d using Finset.induction_on with
  | empty => simpa using C.zero
  | @insert j d hj ih =>
    simp only [Finset.sum_insert hj]
    filter_upwards [ih, C.add (f j) (∑ k ∈ d, f k)] with i hi ha
    rw [ha,hi]

omit [∀ i, Finite (X i)] in
theorem rep_dot (w v : s → R) :
    ∀ᶠ i in u, C.rep (∑ j, w j * v j) i = ∑ j, C.rep (w j) i * C.rep (v j) i := by
  filter_upwards [rep_sum C (fun j => w j * v j) Finset.univ,
    eventually_all.mpr (fun j => C.mul (w j) (v j))] with i hi hm
  rw [hi]
  exact Finset.sum_congr rfl fun j _ => hm j

theorem killed_map (Q : BProbe L I (V r X)) (M : Matrix r s R) (w : s → R) :
    w ∈ killed C (Q.pull (actM C M)) ↔ M.mulVec w ∈ killed C Q := by
  rw [killed_iff,killed_iff,BProbe.pull_pull]
  refine iff_of_eq (congrArg (· = ⊥) (BProbe.pull_congr Q ?_))
  filter_upwards [eventually_all.mpr (fun j => rep_dot C (M j) w)] with i hi x
  funext j
  change ∑ k, C.rep (M j k) i * (C.rep (w k) i * x) =
    C.rep (∑ k, M j k * w k) i * x
  rw [hi,Finset.sum_mul]
  simp only [mul_assoc]

theorem diagonal_kill (F : BProbe L I X) (w : r → R) (hw : ∀ j, w j ∈ ann C F) :
    w ∈ killed C (copies r F) := by
  rw [killed_iff]
  apply le_bot_iff.mp
  refine BProbe.le_iff.mpr fun W x hx => BProbe.has_pull.mpr ⟨hx,?_⟩
  refine World.has_pi.mpr fun j => ?_
  have hs := (mem_ann C F (w j)).mp (hw j)
  have ht : W.Has (F.pull (C.act (w j))).raw x := hx.mono (BProbe.raw_mono hs.le)
  exact (BProbe.has_pull (F := F) (f := C.act (w j)) (x := x)).mp ht |>.2

theorem map_le {F : BProbe L I X} (hf : F.Stable) (M : Matrix r s R) :
    (copies r F).pull (actM C M) ≤ copies s F := by
  refine BProbe.le_iff.mpr fun W x hx => BProbe.has_pull.mpr ⟨hx.mono (copies s F).floor,?_⟩
  refine World.has_pi.mpr fun j => ?_
  have h (k : s) := (BProbe.has_pull.mp ((World.has_pi.mp hx k).mono
    (BProbe.raw_mono (C.star_le hf (M j k))))).2
  have hsum := World.has_sum (d := Finset.univ) (fun k _ => h k)
  exact hsum.congr (.of_forall fun i => funext fun y => by
    simp only [Finset.sum_apply,Coeff.act_apply]; rfl)

end
end Erdos366.Drop
