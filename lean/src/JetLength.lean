import ChangeImage
/-! Intrinsic valuation length. A chain bids the sum of lower bounds
for the Teichmüller annihilators of its successive factors. A potential
gives simultaneous upper bounds on all possible bids. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes}

variable (F : Fontaine p) {M : Type} [AddCommGroup M] [Module F.A M]

def Cross (U V : Submodule F.A M) (a : F.A) : Prop :=
  ∀ x ∈ V, a • x ∈ U

inductive Chain : Submodule F.A M → Submodule F.A M → ℝ → Prop where
  | step {U V : Submodule F.A M} {r : ℝ} (le : U ≤ V)
      (lb : ∀ a ∈ F.T, a ≠ 0 → Cross F U V a → r ≤ ord p (F.θ a)) :
      Chain U V r
  | trans {U V W : Submodule F.A M} {c d : ℝ} :
      Chain U V c → Chain V W d → Chain U W (c + d)

def Control (w : Submodule F.A M → ℝ) : Prop :=
  ∀ U V, U ≤ V → ∀ ε : ℝ, 0 < ε →
    ∃ a ∈ F.T, a ≠ 0 ∧ Cross F U V a ∧ ord p (F.θ a) < w U - w V + ε

def Sized (M : Type) [AddCommGroup M] [Module F.A M] (r : ℝ) : Prop :=
  Chain F (⊥ : Submodule F.A M) ⊤ r ∧
  ∃ w : Submodule F.A M → ℝ, w ⊥ - w ⊤ = r ∧ Control F w

def length (M : Type) [AddCommGroup M] [Module F.A M] : ℝ :=
  sSup {r | Chain F (⊥ : Submodule F.A M) ⊤ r}

theorem chain_upper {U V : Submodule F.A M} {r : ℝ} {w : Submodule F.A M → ℝ}
    (h : Chain F U V r) (hw : Control F w) : r ≤ w U - w V := by
  induction h with
  | @step U V r _le lb =>
    by_contra! hr
    obtain ⟨a, ha, hne, hcross, hh⟩ := hw U V _le _ (sub_pos.mpr hr)
    linarith [lb a ha hne hcross]
  | trans _ _ ih ik => linarith

theorem Sized.eq_length {r : ℝ} (h : Sized F M r) : length F M = r := by
  obtain ⟨low, w, hw, hc⟩ := h
  exact IsGreatest.csSup_eq (s := {t | Chain F (⊥ : Submodule F.A M) ⊤ t})
    ⟨low, fun _ ht => (chain_upper F ht hc).trans_eq hw⟩

#print axioms chain_upper
#print axioms Sized.eq_length
end
end Global366.Jet
