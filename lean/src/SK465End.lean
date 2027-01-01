import SK459End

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


open scoped ComplexConjugate
variable {F : Type} [Field F] [CharZero F] {N : ℕ}
  (τ : F →+* ℂ) (q : Fin 2 → Fin (N+1) → ℚ) (u : Fin N → ℚ)
  (hq : ∀ i j, 0 < q i j) (hu : ∀ j, |u j| < 1)
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

def tangent465 (a : ℚ) : ℚ := 2*a/(1+a^2)
def height465 (a : ℚ) : ℚ := (1-a^2)/(1+a^2)

theorem positive465 {a : ℚ} (ha : |a| < 1) : 0 < height465 a := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ha
  exact div_pos (by nlinarith) (by positivity)

theorem circle465 (a : ℚ) : tangent465 a ^ 2 + height465 a ^ 2 = 1 := by
  have hn : 0 < 1+a^2 := by positivity
  unfold tangent465 height465
  field_simp
  ring

theorem sqrt465 {a : ℚ} (ha : |a| < 1) :
    Real.sqrt (1-|(tangent465 a : ℝ)|^2) = (height465 a : ℝ) := by
  have hp : (0:ℝ) < height465 a := by exact_mod_cast positive465 ha
  have h : (tangent465 a : ℝ)^2 + (height465 a : ℝ)^2 = 1 := by exact_mod_cast circle465 a
  rw [sq_abs,show 1-(tangent465 a : ℝ)^2 = (height465 a : ℝ)^2 by linarith,
    Real.sqrt_sq hp.le]

def unit465 (F : Type) [Field F] [CharZero F] (q : ℚ) (h : 0 < q) : Fˣ :=
  Units.mk0 (q:F) (by exact_mod_cast h.ne')

def frame465 (F : Type) [Field F] [CharZero F]
    (hq : ∀ i j, 0 < q i j) (hu : ∀ j, |u j| < 1) : Frame442 F N where
  c j := (tangent465 (u j) : F)
  C j := (tangent465 (u j) : F)
  r j := unit465 F _ (hq 0 j)
  s j := unit465 F _ (hq 1 j)
  t j := unit465 F _ (positive465 (hu j))

omit [CharZero F] in
theorem real465 (a : ℚ) : conj (τ (a:F)) = τ (a:F) := by simp

omit [CharZero F] in
theorem fixed465 (r : Fin (N+1) → Fˣ) (t : Fin N → Fˣ) (j : Fin N)
    (hr : conj (τ (r j.castSucc)) = τ (r j.castSucc))
    (ht : conj (τ (t j)) = τ (t j)) :
    conj (τ (ratio442 r t j)) = τ (ratio442 r t j) := by
  rw [ratio442,Units.val_inv_eq_inv_val,Units.val_mul,map_inv₀,map_mul,map_inv₀,map_mul,hr,ht]

include hq hu in
theorem reality465 : reality459 τ (frame465 q u F hq hu) := by
  constructor
  · intro j
    rw [Complex.star_def]
    exact (real465 τ _).symm
  · intro j
    change τ (height465 (u j):F) = (Real.sqrt (1-‖τ (tangent465 (u j):F)‖^2) : ℂ)
    rw [map_ratCast,map_ratCast,Complex.norm_ratCast,sqrt465 (hu j)]
    norm_cast
  · intro j
    exact fixed465 τ _ _ j (real465 τ _) (real465 τ _)
  · intro j
    exact fixed465 τ _ _ j (real465 τ _) (real465 τ _)

include hu in
theorem limit465 : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ j, |(tangent465 (u j):ℝ)| ≤ r := by
  have h (j) : |(tangent465 (u j):ℝ)| < 1 := by
    have hp : (0:ℝ) < height465 (u j) := by exact_mod_cast positive465 (hu j)
    have he : (tangent465 (u j):ℝ)^2 + (height465 (u j):ℝ)^2 = 1 := by exact_mod_cast circle465 (u j)
    rw [abs_lt]
    constructor <;> nlinarith
  have he : ∀ᶠ r in 𝓝[<] (1:ℝ), ∀ j, |(tangent465 (u j):ℝ)| < r :=
    eventually_all.mpr (fun j => (eventually_gt_nhds (h j)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨r,ha,hb,hc⟩ := (he.and ((eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
  exact ⟨r,hb.le,hc,fun j => (ha j).le⟩

include hq hu in
theorem simultaneous465 (F : Type) [Field F] [CharZero F] :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ τ : F →+* ℂ,
      sizes458 τ (frame465 q u F hq hu) (fun i j => (q i j:ℝ)) (fun j => (height465 (u j):ℝ)) r ∧
      reality459 τ (frame465 q u F hq hu) := by
  obtain ⟨r,h₀,hr,hh⟩ := limit465 u hu
  refine ⟨r,h₀,hr,fun σ => ⟨?_,reality465 σ q u hq hu⟩⟩
  have hm (a : ℚ) (h : 0 < a) : (a:ℝ) = ‖σ (unit465 F a h)‖ := by
    change (a:ℝ) = ‖σ (a:F)‖
    rw [map_ratCast,Complex.norm_ratCast,abs_of_pos (by exact_mod_cast h)]
  refine ⟨fun j => hm _ (hq 0 j),fun j => hm _ (hq 1 j),fun j => hm _ (positive465 (hu j)),?_⟩
  intro j
  change ‖σ (tangent465 (u j):F)‖ ≤ r
  rw [map_ratCast,Complex.norm_ratCast]
  exact hh j


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tangent465
#print axioms Erdos366.Skeleton.Neutral.height465
#print axioms Erdos366.Skeleton.Neutral.positive465
#print axioms Erdos366.Skeleton.Neutral.circle465
#print axioms Erdos366.Skeleton.Neutral.sqrt465
#print axioms Erdos366.Skeleton.Neutral.unit465
#print axioms Erdos366.Skeleton.Neutral.frame465
#print axioms Erdos366.Skeleton.Neutral.real465
#print axioms Erdos366.Skeleton.Neutral.fixed465
#print axioms Erdos366.Skeleton.Neutral.reality465
#print axioms Erdos366.Skeleton.Neutral.limit465
#print axioms Erdos366.Skeleton.Neutral.simultaneous465
