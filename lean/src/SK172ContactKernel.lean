import SK171Mean
import ChangeBuild
import OAI.NumberTheory.Beal.Jets.PrismConstruction

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.RealLocal Global366.Jet.L63
open Erdos366.Layer Erdos366.Transport Erdos366.Cells MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 7200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

variable {p : Nat.Primes} {N : ℕ}

omit [IsGalois ℚ E] [NumberField E] in
private theorem slotNat (k : ℕ) (g : Fontaine.Branch p E) :
    slotEv (prism p) (k : ℤ) g = (prism p).ev k g := by
  simp only [slotEv, signedFrob, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
  rfl

private theorem slotNorm (r s : ℕ) (a b : Fontaine.Branch p E) :
    ‖(Erdos366.Jets.actual (r:ℤ) a).e (Erdos366.Jets.actual (s:ℤ) b).ξ‖ =
    ‖(Change.actual (prism p) E).ev (r,a) ((Change.actual (prism p) E).eta (s,b))‖ := by
  let T := Change.actual (prism p) E
  have hev (k : ℕ) (g : Fontaine.Branch p E) :
      slotEv (prism p) (k:ℤ) g = T.ev (k,g) := by rw [slotNat]; rfl
  have hker (x : T.R) : slotXi (prism p) (s:ℤ) b ∣ x ↔ T.eta (s,b) ∣ x := by
    have hh := slotEv_zero (prism p) (s:ℤ) b x
    rw [hev] at hh
    exact hh.symm.trans (T.ker _ _)
  have mono (x y : T.R) (h : x ∣ y) : ‖T.ev (r,a) y‖ ≤ ‖T.ev (r,a) x‖ := by
    obtain ⟨z,rfl⟩ := h
    rw [map_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (T.norm_ev_le_one _ _)
  change ‖slotEv (prism p) (r:ℤ) a (slotXi (prism p) (s:ℤ) b)‖ = _
  rw [hev]
  exact le_antisymm (mono _ _ ((hker _).mp dvd_rfl)) (mono _ _ ((hker _).mpr dvd_rfl))

/-- On nonnegative shifts the signed jet and the normalized prism
have the same discounted valuation, including the diagonal convention. -/
theorem contactNat (v : PPlace E p.val) (i j : Fin N) (g h : Gal(E/ℚ)) :
    Erdos366.Jets.contact (j.val:ℤ) (atBranch v h) (i.val:ℤ) (atBranch v g) =
      Real.log p.val * ((1/(p.val:ℝ)^i.val) * fullKernel v i j g h) := by
  rw [Erdos366.Jets.contact, slotNorm, zpow_natCast, fullKernel, fullRaw]
  split
  · next he =>
      obtain ⟨rfl,he⟩ := he
      rw [he, ((Change.actual (prism p) E).ker _ _).mpr dvd_rfl]
      simp
  · rw [SymStep.ord]
    have hp : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.property.one_lt)
    field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.contactNat
