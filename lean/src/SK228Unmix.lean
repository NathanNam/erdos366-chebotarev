import SK228Taps
import SK228Invert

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



open WindowPrice
open scoped BigOperators
variable {C D : Type} [Fintype C] [Fintype D] (r : Readings E C G)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)

omit [IsGalois ℚ E] in
/-- At a common absolute depth we may now undo the mixing of the words.
This step requires equal depths also in the first index. -/
theorem unmix228 (M : Matrix D C (𝓞 E)) (hm : Function.Injective M.mulVec)
    (t : ℝ) {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) :
    (tensor228 r M (fun _ => t)).read Z = (raw228 r t).read Z := by
  let s : Readings E C G := {r with floor := fun _ => 0}
  have he : tensor228 r M (fun _ => t) = extension s M (fun _ => t) := by
    simp only [s,extension,zero_add]
    rfl
  rw [he]
  refine Read.ext fun W u hu => ?_
  rw [seesUniform228 s M hm t Z, seesRaw228 r t Z hu, and_iff_right hu]
  have heq (b : Fin (batch G)) (c : C) :=
    atMatrix228 (W := W) r.mix r.unimodular.1
      (fun j w i => r.value i b c (u j w)) t
  change (∀ i b c, W.At (up (0+t)) (fun j w => component r i b c (u j w))) ↔ _
  rw [zero_add]
  exact ⟨fun h i b c => (heq b c).mp (fun a => h a b c) i,
    fun h i b c => (heq b c).mpr (fun a => h a b c) i⟩

omit [IsGalois ℚ E] in
theorem uniform228 (M : Matrix D C (𝓞 E)) (hm : Function.Injective M.mulVec)
    (t debit : ℝ) :
    value228 r sys pr l M debit (fun _ => t) =
      sys.C.cost (prior228 r pr l + raw228 r t) / normalizer r - debit := by
  have he : sys.C.cost (prior228 r pr l + tensor228 r M (fun _ => t)) =
      sys.C.cost (prior228 r pr l + raw228 r t) := by
    apply sys.C_transfer.cost_congr
    intro Z
    rw [Test.read_add,Test.read_add,unmix228 r M hm t]
  rw [value228,he]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unmix228
#print axioms Erdos366.Skeleton.Neutral.uniform228
