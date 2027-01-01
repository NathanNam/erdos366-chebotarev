import SK1157Trade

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


open Real Finset Gauss PowerPrice
open scoped BigOperators
set_option maxHeartbeats 4500000
set_option maxRecDepth 65000

variable {K F X A J : Type} [Field K] [Field F] {I : A → Type}
    [Fintype A] [∀ a, Fintype (I a)] [Fintype X] [Nonempty X]
    (R : Rig F X I) (σ : F →+* ℂ)


variable [Fintype J] [Nonempty J]
    {Λ : Type} {H D : Λ → Type} {N : Λ → ℕ}
    [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (W : ∀ a, Plan692 (H a) (D a) (N a))

/- No penalty on the entire auxiliary block, including any power
    markers assigned there. This holds for the actual fee vector too. -/
omit [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)] in
theorem fixed1157 {U : Type} (N : Λ → ℕ) (j : U) (δ : ℝ)
    (y : Layout1106 D N U n → ℝ) (f : Mark1106 D n → ℝ) :
    (y + (-δ) • fee1076 (D:=D) (N:=N) (J:=U) f) (aux1106 N j) = y (aux1106 N j) := by
  change y (aux1106 N j) + -δ * 0 = _
  ring

/-- Even an error of κ in the first state forces a growing normalized
    archimedean charge when a power leg is fed in via the auxiliary trial. -/
theorem clash1157 (e : K →+* F) (radius : (K →+* ℂ) → Var X I → ℝ)
    (G₀ : (K →+* ℂ) → ℝ) (sign : J → Var X I → Bool)
    (hA : R.trial.Arch e radius G₀ sign) (a : A) (i : I a)
    (hu : ∀ x, ‖σ (R.coeff a i x)‖ = 1)
    (b t : ℕ) (hb : 0 < b) (ht : 0 < t) (hsize : b*t < Nat.card X)
    (κ M : ℝ) (hk : 0 < κ) (y : Layout1106 D N (Var X I) n → ℝ)
    (hkeep : let j : Var X I := .inr (a,⟨b*t,hsize⟩)
             y (aux1106 N j) - κ ≤ state1075 y (change1076 W (radius (σ.comp e))) κ b M
               (some (aux1106 N j))) :
    κ * (t * radius (σ.comp e) (.inl ⟨a,i⟩) - 1) ≤ 2 * (κ/b * G₀ (σ.comp e)) := by
  let j : Var X I := .inr (a,⟨b*t,hsize⟩)
  have hp : 0 < (b:ℝ) := by positivity
  have h := trade1157 R σ e radius G₀ sign hA a i hu ⟨b*t,hsize⟩ (Nat.mul_pos hb ht).ne'
  change ((↑(b*t : ℕ) : ℝ) * radius (σ.comp e) (.inl ⟨a,i⟩) + radius (σ.comp e) j) ≤ _ at h
  rw [Nat.cast_mul] at h
  change y (aux1106 N j) - κ ≤ y (aux1106 N j) + κ/b * radius (σ.comp e) j at hkeep
  have hl := mul_le_mul_of_nonneg_left h (div_pos hk hp).le
  rw [mul_add,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hl
  linarith only [hl,hkeep]

/-- All large power grids conflict with any fixed O(b) charge cap
    at a fixed positive log radius. -/
theorem grid1157 (κ r C : ℝ) (hk : 0 < κ) (hr : 0 < r) :
    ∃ t : ℕ, 0 < t ∧ ∀ b : ℕ, t < b → b*t < b^2 ∧
      ∀ ρ G₀ : ℝ, r ≤ ρ → G₀ ≤ b*C →
        ¬κ * (t*ρ-1) ≤ 2*(κ/b*G₀) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max 0 ((2*C+1)/r))
  have h₁ := lt_of_le_of_lt (le_max_left _ _) ht
  have h₂ := (div_lt_iff₀ hr).mp (lt_of_le_of_lt (le_max_right _ _) ht)
  have ht' : 0 < t := Nat.cast_pos.mp h₁
  refine ⟨t,ht',fun b hb => ?_⟩
  have hb' := ht'.trans hb
  have hp : 0 < (b:ℝ) := by positivity
  refine ⟨by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hb hb',?_⟩
  intro ρ G₀ hρ hG
  have hm := mul_le_mul_of_nonneg_left hG (div_pos hk hp).le
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hm
  have hl := mul_lt_mul_of_pos_left
    (h₂.trans_le (mul_le_mul_of_nonneg_left hρ h₁.le)) hk
  linarith only [hl,hm]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fixed1157
#print axioms Erdos366.Skeleton.Neutral.clash1157
#print axioms Erdos366.Skeleton.Neutral.grid1157
