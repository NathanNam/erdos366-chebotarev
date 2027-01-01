import SK228End
import SK147Ground
import SK147Grid
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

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


section
variable {C D : Type} [Fintype C] [Fintype D] {ι : Type} {u : Ultrafilter ι}
  {L : Series u} {W : World L} {c : Cut} {h : ℝ} {m : ℕ}

omit [IsGalois ℚ E] [NumberField E] [Fintype D] in
/-- An integral linear combination of taps at a common modulus and height
requires no additional information. -/
theorem sendMatrix230 (M : Matrix D C (𝓞 E)) (z : W.Val (fun _ => C → 𝓞 E))
    (hz : ∀ i, W.HasTapMod c h m (fun j w => z j w i)) (a : D) :
    W.HasTapMod c h m (fun j w => M.mulVec (z j w) a) :=
  World.hasTapMod_pointwise_sum (s := Finset.univ)
    (x := fun i j w => M a i * z j w i) (fun i _ => (hz i).mul_left (M a i))

omit [IsGalois ℚ E] [NumberField E] in
/-- A bijective matrix over the ring of integers also permits the reverse
calculation, without needing any assumption on the modulus. -/
theorem tapMatrix230 (M : Matrix D C (𝓞 E)) (hM : Function.Bijective M.mulVec)
    (z : W.Val (fun _ => C → 𝓞 E)) :
    (∀ a, W.HasTapMod c h m (fun j w => M.mulVec (z j w) a)) ↔
      ∀ i, W.HasTapMod c h m (fun j w => z j w i) := by
  refine ⟨?_, sendMatrix230 M z⟩
  intro hy i
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hM.2
  have inv (x : C → 𝓞 E) : B.mulVec (M.mulVec x) = x := by
    apply hM.1
    rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
  exact (sendMatrix230 B (fun j w => M.mulVec (z j w)) hy i).congr
    (.of_forall fun j => funext fun w => congrFun (inv (z j w)) i)
end

omit [IsGalois ℚ E] in
/-- Priming all positions at once at the greater prefix depth gives exactly
the same reading as taking the unprimed prefixes there. -/
theorem deeper230 {C : Type} [Fintype C] (r : Readings E C G)
    (pr : Finset Nat.Primes) (l k : ℕ) {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) :
    (deeper r pr l k).read Z = (prefixes r pr (l+k)).read Z := by
  refine Read.ext fun W x hx => ?_
  rw [deeper, prefixes, seesGrid, seesGrid]
  have unit (a : Fin r.A) (b : Fin (batch G)) (c : C) :
      signal r a b (fun j => if c = j then 1 else 0) = component r a b c :=
    signalUnit r a b c _ (fun _ => rfl)
  have eqv (b : Fin (batch G)) (c : C) :
      (∀ a, W.HasTapMod (.full r.out) ((G:ℝ)^250) (modulus pr (l+k))
        (fun j w => signal r a b (fun i => if c = i then 1 else 0) (x j w))) ↔
      ∀ a, W.HasTapMod (.full r.out) ((G:ℝ)^250) (modulus pr (l+k))
        (fun j w => r.value a b c (x j w)) := by
    simp only [unit]
    exact tapMatrix230 (W := W) r.mix r.unimodular (fun j w a => r.value a b c (x j w))
  constructor
  · intro h
    refine ⟨hx,fun a b c => (seesCell Z _ _).mpr ⟨hx,?_⟩⟩
    exact (eqv b c).mp (fun i => ((seesCell Z _ _).mp (h.2 i b c)).2) a
  · intro h
    refine ⟨hx,fun a b c => (seesCell Z _ _).mpr ⟨hx,?_⟩⟩
    exact (eqv b c).mpr (fun i => ((seesCell Z _ _).mp (h.2 i b c)).2) a

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sendMatrix230
#print axioms Erdos366.Skeleton.Neutral.tapMatrix230
#print axioms Erdos366.Skeleton.Neutral.deeper230
