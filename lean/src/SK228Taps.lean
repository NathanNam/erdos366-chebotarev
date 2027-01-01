import SK212End
import SK203Mono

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

/-- Simultaneous literal taps with one depth for each pair of row indices. -/
def tensor228 (M : Matrix D C (𝓞 E)) (z : Fin r.A × D → ℝ) : Test E r.env :=
  ∑ a, ∑ b, ∑ j, Test.tap (literal r a b (M j)) (z (a,j))

/-- Coordinate outputs in their original order, without either matrix. -/
def raw228 (t : ℝ) : Test E r.env :=
  ∑ a, ∑ b, ∑ c, Test.tap ⟨.full r.out, r.value a b c, r.typed a b c, 0⟩ t

/-- Keep the background, markers and prefix in the comparison. -/
def prior228 : Test E r.env := r.background + r.markers + prefixes r pr l

def value228 (M : Matrix D C (𝓞 E)) (debit : ℝ) (z : Fin r.A × D → ℝ) : ℝ :=
  sys.C.cost (prior228 r pr l + tensor228 r M z) / normalizer r - debit

omit [IsGalois ℚ E] in
theorem monotone228 (M : Matrix D C (𝓞 E)) (debit : ℝ) :
    Monotone (value228 r sys pr l M debit) := by
  intro u v huv
  have hn : 0 < normalizer r :=
    mul_pos (mul_pos (Nat.cast_pos.mpr r.many) (batch_pos G)) r.out.mass_pos
  unfold value228
  refine sub_le_sub (div_le_div_of_nonneg_right (sys.C_transfer.cost_le ?_) hn.le) le_rfl
  intro Z
  simp only [Test.read_add]
  refine sup_le_sup le_rfl ?_
  simp only [tensor228,Test.read_sum,Test.read_tap]
  refine Finset.sup_mono_fun fun a _ => Finset.sup_mono_fun fun b _ =>
    Finset.sup_mono_fun fun j _ => ?_
  exact Tap.read_mono Z _ (huv (a,j))

omit [IsGalois ℚ E] in
theorem seesRaw228 (t : ℝ) {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
    {W : World Z.series} {u : W.Val (fun _ => r.Ω)} (hu : W.Assigns (fun _ => r.env) u) :
    W.Sees ((raw228 r t).read Z) u ↔
      ∀ i b c, W.At (up t) (fun q w => r.value i b c (u q w)) := by
  simp only [raw228,Test.read_sum,Test.read_tap,Tap.sees_read,World.sees_finset_sup,
    Finset.mem_univ,forall_true_left,hu,true_and]
  exact forall_congr' fun i => forall_congr' fun b => forall_congr' fun c =>
    World.hasTapMod_iff_at (hu.typed (.of_forall fun _ => r.typed i b c)) (hu.zero.map _)

omit [IsGalois ℚ E] in
theorem tensorExtension228 (M : Matrix D C (𝓞 E)) (h : D → ℝ) :
    tensor228 r M (fun ij => r.floor ij.1 + h ij.2) = extension r M h := rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tensor228
#print axioms Erdos366.Skeleton.Neutral.raw228
#print axioms Erdos366.Skeleton.Neutral.prior228
#print axioms Erdos366.Skeleton.Neutral.value228
#print axioms Erdos366.Skeleton.Neutral.monotone228
#print axioms Erdos366.Skeleton.Neutral.seesRaw228
#print axioms Erdos366.Skeleton.Neutral.tensorExtension228
