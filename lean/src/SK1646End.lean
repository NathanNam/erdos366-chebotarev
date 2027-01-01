import SK1643End
import SK1634End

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
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 900000
set_option maxRecDepth 12700
variable {C D A B J : Type} [Fintype C] [Fintype D] [Fintype A] [Fintype B] [Fintype J]

def charge1646 (w : TestPrice E) (r : Readings E C G) (pr : Finset Nat.Primes) (l : ℕ)
    (M : Matrix A C (𝓞 E)) (h : A → ℝ) : ℝ :=
  (w.cost (base r pr l + extension r M h) - w.cost (base r pr l)) / normalizer r

theorem aff1646 (r : Readings E C G) (pr : Finset Nat.Primes) (l : ℕ)
    (M : Matrix A C (𝓞 E)) (h : A → ℝ) :
    TestPrice.Aff (fun w => charge1646 w r pr l M h) := by
  exact ((TestPrice.Aff.cost _).sub (.cost _)).div_const _

theorem cold1646 (sys : WindowPrice.System E) (r : Readings E C G) (pr : Finset Nat.Primes)
    (l : ℕ) (M : Matrix A C (𝓞 E)) (h : A → ℝ) :
    charge1646 sys.C r pr l M h = increment r sys pr l M h := by
  rfl

theorem four1646 (sys : WindowPrice.System E) (v : FinPlace E)
    (r : J → Readings E C G) (t : Readings E D G) (pr : Finset Nat.Primes) (l : ℕ)
    (M : J → Matrix A C (𝓞 E)) (h : A → ℝ)
    (R : J → Matrix B C (𝓞 E)) (k : B → ℝ) (H b V lower : ℝ)
    (hhot : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ Z : ScaledModel v κ,
      lower ≤ ∑ j, (charge1646 Z.testPrice (r j) pr l (M j) h +
        charge1646 Z.testPrice (r j) pr l (R j) k -
        2 * charge1646 Z.testPrice (r j) pr l (1 : Matrix C C (𝓞 E)) (fun _ => H/2) -
        2 * (charge1646 Z.testPrice (shiftObs187 t (H/2)) pr l (1 : Matrix D D (𝓞 E)) (fun _ => b) - V))) :
    lower ≤ ∑ j, (increment (r j) sys pr l (M j) h + increment (r j) sys pr l (R j) k -
      2 * increment (r j) sys pr l (1 : Matrix C C (𝓞 E)) (fun _ => H/2) -
      2 * (increment (shiftObs187 t (H/2)) sys pr l (1 : Matrix D D (𝓞 E)) (fun _ => b) - V)) := by
  have hm (j : J) := aff1646 (r j) pr l (1 : Matrix C C (𝓞 E)) (fun _ => H/2)
  have hu := aff1646 (shiftObs187 t (H/2)) pr l (1 : Matrix D D (𝓞 E)) (fun _ => b)
  have hh (j : J) := (((aff1646 (r j) pr l (M j) h).add
    (aff1646 (r j) pr l (R j) k)).sub ((hm j).const_mul 2)).sub
    ((hu.sub (.const V)).const_mul 2)
  have hs := TestPrice.Aff.sum Finset.univ (fun j _ => hh j)
  exact affine1643 sys v (.const lower) hs hhot

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.charge1646
#print axioms Erdos366.Skeleton.Neutral.aff1646
#print axioms Erdos366.Skeleton.Neutral.cold1646
#print axioms Erdos366.Skeleton.Neutral.four1646
