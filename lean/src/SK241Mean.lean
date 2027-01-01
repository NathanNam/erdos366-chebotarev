import SK241Sample
import SK241Cross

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
open scoped BigOperators

variable {ν I J X : Type} [Fintype I] [Fintype J] [Fintype (ν → Bool)]
  [Fintype X]

/-- The coupled block at one assignment, with the same two signs
in the off-diagonal entry and the selected linear coordinates. -/
def signedQ241 (u : I → ν) (v : J → ν) (i : I) (j : J)
    (z : I → ℂ) (w : J → ℂ) (c : ℂ) (t : ν → Bool) : ℝ :=
  let ξ := if t (u i) then -(if t (v j) then -c else c) else (if t (v j) then -c else c)
  let U := ∑ l, if t (u l) then -z l else z l
  let V := ∑ k, if t (v k) then -w k else w k
  Erdos366.Change.Q !![(0:ℂ),ξ;ξ,0] ![U,V]

/-- Only the nominated signal coordinate is required to be conjugate.
All other coordinates are charged through the total second moment. -/
theorem meanQ241 (u : I → ν) (v : J → ν) (hu : Function.Injective u) (hv : Function.Injective v)
    (hd : ∀ i j, u i ≠ v j) (z : X → I → ℂ) (w : X → J → ℂ) (i : I) (j : J)
    (a : X → ℂ) (l r : ℂ) {R y : ℝ} (hR : 0 < R)
    (hz : ∀ x, z x i = l * a x / y) (hw : ∀ x, w x j = r * star (a x) / y)
    (hc : ‖l * r / (R:ℂ)‖ < 1) :
    let c := l * r / (R:ℂ)
    let s := 𝔼 x, ‖a x‖^2
    let e := 𝔼 x, ((∑ k, ‖z x k‖^2) + (∑ k, ‖w x k‖^2))
    (𝔼 t : ν → Bool, 𝔼 x, signedQ241 u v i j (z x) (w x) c t) =
      (e - 2 * (R * ‖c‖^2 * (s / y^2))) / (1 - ‖c‖^2) := by
  intro c s e
  rw [expect_comm]
  have h (x : X) :
      (𝔼 t : ν → Bool, signedQ241 u v i j (z x) (w x) c t) =
        ((∑ k, ‖z x k‖^2) + (∑ k, ‖w x k‖^2) - 2 * (R * ‖c‖^2 * (‖a x‖^2 / y^2))) /
          (1 - ‖c‖^2) := by
    refine (sample241 u v hu hv hd (z x) (w x) i j c hc).trans ?_
    rw [hz,hw]
    have hh := crossPhase241 (y := y) hR l r (a x)
    unfold c
    rw [hh]
  simp_rw [h]
  rw [← expect_div,expect_sub_distrib,← mul_expect,← mul_expect,← expect_div]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.signedQ241
#print axioms Erdos366.Skeleton.Neutral.meanQ241
