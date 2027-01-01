import SK1649End
import SK1638End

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


open WindowPrice Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
omit [IsGalois ℚ E]
variable {C A B : Type} [Fintype C] [Fintype A] [Fintype B]
    (r : Readings E C G) (pr : Finset Nat.Primes) (l : ℕ)
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
    (M : Matrix A C (𝓞 E)) (h : A → ℝ) (R : Matrix B C (𝓞 E)) (k : B → ℝ)
    (s : ℝ)

theorem raw1659 :
    Asymptotic.const Z.U (normalizer r * charge1646 Z.testPrice r pr l M h) =
      ((base r pr l + extension r M h).read Z).cost - ((base r pr l).read Z).cost := by
  have hn : 0 < normalizer r :=
    mul_pos (mul_pos (Nat.cast_pos.mpr r.many) (batch_pos G)) r.out.mass_pos
  unfold charge1646
  rw [mul_div_cancel₀ _ hn.ne',map_sub,Z.const_testPrice,Z.const_testPrice]

theorem endpoints1659 (J : Asymptotic Z.U)
    (hJ : ((middle1638 r pr l s).read Z).cost + J ≤
      (1/2 : ℝ) • (((base r pr l + extension r M h).read Z).cost +
        ((base r pr l + extension r R k).read Z).cost)) :
    J ≤ Asymptotic.const Z.U (normalizer r * (charge1646 Z.testPrice r pr l M h +
      charge1646 Z.testPrice r pr l R k -
      2 * charge1646 Z.testPrice r pr l (ident1615 E C) (fun _ => s)) / 2) := by
  have eq (a b c t : ℝ) :
      t * (a + b - 2 * c) / 2 = (1/2:ℝ) • (t * a + t * b) - t * c := by
    rw [smul_eq_mul]
    ring
  rw [eq,map_sub,map_smul,map_add,raw1659,raw1659,raw1659]
  refine (le_sub_iff_add_le'.mpr hJ).trans_eq ?_
  unfold middle1638 ident1615
  module

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raw1659
#print axioms Erdos366.Skeleton.Neutral.endpoints1659
