import SK411Bound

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
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)
set_option maxHeartbeats 7500000

variable {N : ℕ} {A : Type} [CommRing A] (φ : A →+* K)
    (e : Fin (N+1) → A) (r : Fin (N+1) → Aˣ) (t : Fin N → Aˣ)
    (J g : Fin N → A)

theorem factor411 (i : Fin N) (z d B : K)
    (he : φ (e i.succ) ≠ 0) (hd : d ≠ 0)
    (hj : ∀ j, v (φ (J j)) = 1) (hz : v z = 1)
    (hB : v (φ (r i.castSucc) * φ (t i) * φ (g i) * B * d⁻¹) < v (φ (e i.succ))) :
    let w := φ (Fin.lastCases (motive:=fun _ => A) 1 J i.succ)
    let h := quotient411 (φ (e i.succ)) (φ (J i)) w z d
      (φ (r i.castSucc)) (φ (t i)) (φ (g i)) B
    φ (debit408 e r t J g i) * B = (φ (prefix407 e J i.succ)*z*d)*h ∧ v h < 1 := by
  intro w h
  have hw' (j : Fin (N+1)) : v (φ (Fin.lastCases (motive:=fun _ => A) 1 J j)) = 1 := by
    cases j using Fin.lastCases with
    | last => simp
    | cast j => rw [Fin.lastCases_castSucc,hj]
  have hw : v w = 1 := hw' _
  obtain ⟨hc,hl⟩ := exact411 v he hd (hj i) hw hz hB
  refine ⟨?_,hl⟩
  have hp : φ (prefix407 e J i.succ) =
      φ (prod333 (rotated407 e J) i.castSucc) * (φ (e i.succ) * φ (J i) * w) := by
    rw [prefix407,next333,map_mul,map_mul]
    have ha : φ (rotated407 e J i.succ) = φ (e i.succ)*φ (J i) := by
      rw [rotated407,Fin.cases_succ,map_mul]
    rw [ha]
    change _ * _ * w = _
    ring
  rw [debit408,map_mul,map_mul,map_mul,hp]
  change (φ _ * (φ _ * φ _ * φ _)) * B = _ * h
  rw [mul_assoc _ (_ * _ * _) B,← hc]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.factor411
