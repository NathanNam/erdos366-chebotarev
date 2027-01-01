import SK411End
import SK412End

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


open Finset
variable {A K : Type} [CommRing A] [Field K] (v : AbsoluteValue K ℝ)
    (φ : A →+* K) {R : ℝ} {N : ℕ}
    (D : A) (e : Fin (N+1) → A) (r : Fin (N+1) → Aˣ) (t : Fin N → Aˣ)
    (J g : Fin N → A)
set_option maxHeartbeats 7900000

def via414 (i : Fin N) (z d : K) : K → K :=
  quotient411 (φ (e i.succ)) (φ (J i))
    (φ (Fin.lastCases (motive:=fun _ => A) 1 J i.succ)) z d
    (φ (r i.castSucc)) (φ (t i)) (φ (g i))

theorem next414 (i : Fin N) {z d f q x : K} (hR : 1 ≤ R)
    (he : φ (e i.succ) ≠ 0) (hd : d ≠ 0)
    (hj : ∀ j, v (φ (J j)) = 1) (hz : v z = 1)
    (hr : v (φ (r i.castSucc)) ≤ R) (ht : v (φ (t i)) ≤ R) (hi : v d⁻¹ ≤ R)
    (hp : v (φ (edge410 e r t i)) ≤ v (φ (e i.succ)) * R^3)
    (hq : v q ≤ v f * R^3) (hx : v x ≤ R)
    (hg : v (φ (g i)) ≤ v (1-φ D) * v (φ (edge410 e r t i)*q*x))
    (hm : v (1-φ D) * v f * R^11 < 1) :
    ∀ B : K, v B ≤ R →
      φ (debit408 e r t J g i) * B =
        (φ (prefix407 e J i.succ)*z*d) * via414 φ e r t J g i z d B ∧
      v (via414 φ e r t J g i z d B) < 1 := by
  intro B hB
  exact factor411 v φ e r t J g i z d B he hd hj hz
    (bound411 v hR he hr ht hB hi hp hq hx hg hm)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.via414
#print axioms Erdos366.Skeleton.Neutral.next414
