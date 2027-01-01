import SK187ShiftTaps
import SK212End
import SK147Ground
import SK147Grid
import OAI.NumberTheory.Beal.SectorTap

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


variable {C D : Type} [Fintype C] [Fintype D]

omit [IsGalois ℚ E] [NumberField E] in
/-- At one common height an injective matrix carries exactly the same
information as its input vector. This also covers a rectangular encoding. -/
theorem atMatrix228 {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
    (M : Matrix D C (𝓞 E)) (hM : Function.Injective M.mulVec)
    (z : W.Val (fun _ => C → 𝓞 E)) (t : ℝ) :
    (∀ i, W.At (up t) (fun j w => M.mulVec (z j w) i)) ↔
      ∀ c, W.At (up t) (fun j w => z j w c) := by
  let y : W.Val (fun _ => D → 𝓞 E) := fun j w => M.mulVec (z j w)
  have hy : W.At (up t) y ↔ ∀ i, W.At (up t) (fun j w => M.mulVec (z j w) i) :=
    World.at_pi
  have hz : W.At (up t) z ↔ ∀ c, W.At (up t) (fun j w => z j w c) :=
    World.at_pi
  rw [← hy, ← hz]
  exact ⟨fun h => h.of_factors (.of_forall fun _ _ _ he => hM he),
    fun h => h.map (fun _ => M.mulVec)⟩

omit [IsGalois ℚ E] [Fintype D] in
/-- A row of the extension reads the corresponding coordinate of the matrix
product after the existing priming operation. -/
theorem signalMatrix228 (r : Readings E C G) (M : Matrix D C (𝓞 E)) (a : Fin r.A)
    (b : Fin (batch G)) (i : D) (w : r.Ω) :
    signal r a b (M i) w = M.mulVec (fun c => component r a b c w) i := by
  unfold signal component Matrix.mulVec dotProduct
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

omit [IsGalois ℚ E] in
/-- Exact literal taps on the full output sector are ordinary observations
at the specified heights. No common-height hypothesis is needed here. -/
theorem seesVectors228 (r : Readings E C G) (M : Matrix D C (𝓞 E)) (h : D → ℝ)
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) {W : World Z.series}
    {u : W.Val (fun _ => r.Ω)} :
    W.Sees ((extension r M h).read Z) u ↔ W.Assigns (fun _ => r.env) u ∧
      ∀ i z j, W.At (up (r.floor i + h j)) (fun q w => signal r i z (M j) (u q w)) := by
  rw [seesExtension]
  refine and_congr_right fun hu => forall_congr' fun i => forall_congr' fun z =>
    forall_congr' fun j => ?_
  have ht : r.env.Typed r.out (signal r i z (M j)) := (literal r i z (M j)).typed
  exact World.hasTapMod_iff_at (hu.typed (.of_forall fun _ => ht))
    (hu.zero.map (fun _ => signal r i z (M j)))

omit [IsGalois ℚ E] in
/-- With a common shift the row index can be removed separately at each
primed position. The floors may vary between positions. -/
theorem seesUniform228 (r : Readings E C G) (M : Matrix D C (𝓞 E))
    (hM : Function.Injective M.mulVec) (t : ℝ)
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) {W : World Z.series}
    {u : W.Val (fun _ => r.Ω)} :
    W.Sees ((extension r M (fun _ => t)).read Z) u ↔ W.Assigns (fun _ => r.env) u ∧
      ∀ i z c, W.At (up (r.floor i + t)) (fun q w => component r i z c (u q w)) := by
  rw [seesVectors228]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun z => ?_
  simp only [signalMatrix228]
  exact atMatrix228 (W := W) M hM (fun q w c => component r i z c (u q w)) (r.floor i + t)

omit [IsGalois ℚ E] in
/-- Equality of the actual readings for a common shift, before taking costs. -/
theorem invert228 (r : Readings E C G) (M : Matrix D C (𝓞 E))
    (hM : Function.Bijective M.mulVec) (t : ℝ)
    {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) :
    (extension r M (fun _ => t)).read L =
      (extension r (1 : Matrix C C (𝓞 E)) (fun _ => t)).read L := by
  have hi : Function.Injective (1 : Matrix C C (𝓞 E)).mulVec := by
    intro a b he
    simpa only [Matrix.one_mulVec] using he
  refine Read.ext fun W u _ => ?_
  rw [seesUniform228 r M hM.1, seesUniform228 r _ hi]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.atMatrix228
#print axioms Erdos366.Skeleton.Neutral.signalMatrix228
#print axioms Erdos366.Skeleton.Neutral.seesVectors228
#print axioms Erdos366.Skeleton.Neutral.seesUniform228
#print axioms Erdos366.Skeleton.Neutral.invert228
