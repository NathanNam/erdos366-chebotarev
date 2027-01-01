import SK483End
import SK226Raw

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


open WindowPrice Finset
open scoped BigOperators
variable {K X J : Type} [Field K] [NumberField K] {E₀ : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] (P : Mux K E₀ J (Fin 2) N)

def sample487 (φ : K →+* ℂ) (x : X) := φ ((P.win 0).x x : K)
def moment487 := 𝔼 φ, 𝔼 x, (‖sample487 P φ x‖^2 + 1)
def mean487 (q t m n y : ℝ) :=
  𝔼 φ, 𝔼 x, slot483 m n (q+t+(m+n)/(2*y)) y (sample487 P φ x)
def log487 (m n h z : ℝ) :=
  (m*Real.log (upper481 m n z) + n*Real.log (lower481 m n z) +
    h*Real.log (height481 m n z))/2

theorem pooled487 {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m)
    (hn : 0 < n) (hy : 1 ≤ y) (hc : moment487 P ≤ y^2) :
    mean487 P q t m n y ≤ (m+n)/2 +
      log487 m n (q+t) (q+t+(m+n)/(2*y)) + extra387 (q+m) (t+n) q t y := by
  let z := q+t+(m+n)/(2*y)
  let L := log487 m n (q+t) z
  let D := extra387 (q+m) (t+n) q t y
  have h : mean487 P q t m n y ≤
      𝔼 φ, 𝔼 x, ((m+n)/2 * ((‖sample487 P φ x‖^2+1)/y^2) + L + D) :=
    expect_le_expect fun φ _ => expect_le_expect fun x _ =>
      (price483 hq ht hm hn hy (sample487 P φ x)).le
  simp only [expect_add_distrib,Fintype.expect_const,← mul_expect,← expect_div] at h
  have hp : 0 < y := zero_lt_one.trans_le hy
  have he := (div_le_one (pow_pos hp 2)).mpr hc
  have hle := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (m+n)/2)
  rw [mul_one] at hle
  simp only [moment487,expect_add_distrib,Fintype.expect_const] at hle
  exact h.trans (add_le_add_left (add_le_add_left hle _) _)

variable [Fintype J]
omit [NumberField K] in
theorem point487 (j : J) (f : X → ℝ) :
    (𝔼 a : J → X, f (a j)) = 𝔼 x, f x :=
  split226 (Equiv.piSplitAt j (fun _ => X)) f

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sample487
#print axioms Erdos366.Skeleton.Neutral.moment487
#print axioms Erdos366.Skeleton.Neutral.mean487
#print axioms Erdos366.Skeleton.Neutral.log487
#print axioms Erdos366.Skeleton.Neutral.pooled487
#print axioms Erdos366.Skeleton.Neutral.point487
