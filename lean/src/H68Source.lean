import H68Segment

namespace Erdos366.Raise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile

variable {D : Z.ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {A : ∀ i, Env (D i)} {θ : ℝ} {δ : Type*} {U : Finset δ}
variable {R₀ R₁ Rm : δ → Read Z.series A}

/-- Spectral 6805–6808. The only moving inputs are actual rectangular
arithmetic jets and extra taps from Segment. B represents an arbitrary
fixed reading in the common context. -/
theorem joint_rectangles (B : Read Z.series A) (hθ : θ ∈ Icc 0 1)
    (h : ∀ k ∈ U, Segment Z θ (R₀ k) (R₁ k) (Rm k)) :
    Read.Interp θ (B ⊔ U.sup R₀) (B ⊔ U.sup R₁) (B ⊔ U.sup Rm) ∧
    (B ⊔ U.sup Rm).cost ≤
      (1-θ) • (B ⊔ U.sup R₀).cost + θ • (B ⊔ U.sup R₁).cost ∧
    (B ⊔ U.sup Rm).cost - B.cost ≤
      (1-θ) • ((B ⊔ U.sup R₀).cost - B.cost) +
        θ • ((B ⊔ U.sup R₁).cost - B.cost) := by
  have hh := fun k (hk : k ∈ U) => segment_joint hθ (h k hk)
  exact ⟨joint_interp B hh,joint_cost B hθ hh,joint_gain B hθ hh⟩

/-- The cost propagation in 7473–7479 for actual lists of rectangles.
The initial lower and endpoint upper estimates are still required. -/
theorem propagate_rectangles (B : Read Z.series A) (S : Asymptotic Z.U) {a s t : ℝ}
    (ha : a < s) (hs : s ≤ t)
    (h : ∀ k ∈ U, Segment Z ((s-a)/(t-a)) (R₀ k) (R₁ k) (Rm k))
    (hl : (s-a) • S ≤ (B ⊔ U.sup Rm).cost - (B ⊔ U.sup R₀).cost)
    (hu : (B ⊔ U.sup R₁).cost - (B ⊔ U.sup R₀).cost ≤ (t-a) • S) :
    (B ⊔ U.sup R₁).cost - (B ⊔ U.sup R₀).cost = (t-a) • S := by
  have hp := sub_pos.mpr (ha.trans_le hs)
  have hθ : (s-a)/(t-a) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ha.le) hp.le, (div_le_one hp).mpr (sub_le_sub hs le_rfl)⟩
  exact joint_saturation B S ha hs (fun k hk => segment_joint hθ (h k hk)) hl hu

end
end Erdos366.Raise
