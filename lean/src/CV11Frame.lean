import CV11Invariant

/- Adapted from OAI/NumberTheory/Beal/WindowPrice/Candidate.lean,
   lines 81–93 and 109–143. Use one invariant mean for both prices. -/
namespace Erdos366.PacketCosts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.WindowPrice.Pool
open Cone OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)
variable (v₀ : FinPlace K) {κ : ℝ}
variable [pr : Profiles]

def realFrame : Frame K where
  C := TestPrice.mean dilation fun g => (frozen Z v₀ g).testPrice
  W v k := if hk : 0 < k then TestPrice.mean dilation (thermal Z v hk) else (Z.coldLab v).testPrice
  v₀ := v₀
  ι := Factor
  lab := frozen Z v₀
  ice := TestPrice.mean_transfer _ (fun _ => ScaledModel.testPrice_at _)
  warm v k hk := by rw [dite_eq_left hk]; exact TestPrice.mean_at _ (thermal_at Z v hk)

variable {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A)

lemma C_cost :
    (realFrame Z v₀).C.cost t = dilation (fun g => (frozen Z v₀ g).testPrice.cost t) := rfl

lemma W_cost (v : FinPlace K) (hk : 0 < κ) :
    ((realFrame Z v₀).W v κ).cost t = dilation (fun g => (thermal Z v hk g).cost t) := by
  simp [realFrame, hk, TestPrice.mean]

/-- Criterion on scale-by-scale costs. -/
lemma true_ok
    (same : t.Taps → ∀ g, (frozen Z v₀ g).testPrice.cost t = (Z.coldLab v₀).testPrice.cost t)
    (hom : ∀ {a : ℝ}, 0 < a → ∀ g, (frozen Z v₀ g).testPrice.cost (t.scale a) =
      a * (frozen Z v₀ g).testPrice.cost t)
    (dom : t.Pure → ∀ v {κ} (hk : 0 < κ) g z,
      (scaledWarm Z v hk g z).testPrice.cost t ≤ (frozen Z v₀ g).testPrice.cost t)
    (pf : ∀ s, t.Covered s → ∀ {κ} (hk : 0 < κ),
      dilation (gap Z v₀ t s hk) ≤ κ * t.fee) :
    (realFrame Z v₀).OK t where
  same g ht := by
    change (frozen Z v₀ g).testPrice.cost t = _
    simp [C_cost, same ht]
    exact same ht g
  hom ha := by simp only [C_cost, hom ha, Mean.mul]
  dom v _ hk ht := by
    rw [C_cost, W_cost _ _ _ _ hk]
    refine dilation.mono (TestPrice.cost_bdd (thermal_at Z v hk) t)
      (TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t) fun g => ?_
    exact (Z.mean v _).le_const
      (TestPrice.cost_bdd (fun z => (scaledWarm Z v hk g z).testPrice_at) t) (dom ht v hk g)
  pf hk _ ht := by
    rw [← sub_le_iff_le_add']
    have h := pf _ ht hk
    unfold gap at h
    simpa only [C_cost, W_cost _ _ _ _ hk, Mean.sub, Mean.sum, Mean.mul]
      using h


end
end Erdos366.PacketCosts
