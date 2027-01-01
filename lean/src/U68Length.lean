import U68Strict

namespace Erdos366.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366 Global366.SymStep Global366.Jet
open Global366.Jet.L63 Global366.Jet.L62 OAI.NumberTheory.Beal.Jets NumberField
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {s t : ℤ} {g h : Fontaine.Branch p K}

variable {u v w : Tilt p} {j k : ℕ}

theorem jet_refined (t : ℤ) (h : Fontaine.Branch p K) (hv : v ≠ 0) (k : ℕ) :
    RRefined (prism p) (algebraMap (prism p).A ((prism p).R K)) (((prism p).R K) ⧸ slotJet t h v k)
      ((k:ℝ) * ord p ((prism p).θ (bracket p v))) := by
  have ht := bracket_mem p v
  have hn := bracket_ne_zero p hv
  let B := actual t h
  exact layers (prism p) (algebraMap (prism p).A ((prism p).R K))
    (cut_regular B (cut_ne B ht hn))
    (one_layer (prism p) _ B.s B.e B.ξ B.incl B.bound B.ker ht hn) k

theorem jet_fg (s : ℤ) (g : Fontaine.Branch p K) (u : Tilt p) (j : ℕ) :
    (slotJet s g u j).FG :=
  Submodule.fg_span ((Set.finite_singleton _).insert _)

theorem strict_drop (s : ℤ) (g : Fontaine.Branch p K) (t : ℤ) (h : Fontaine.Branch p K)
    (hv : v ≠ 0) (hn : ¬ slotJet s g u j ≤ slotJet t h v k) :
    aLength p ((prism p).R K) (((prism p).R K) ⧸ (slotJet s g u j ⊔ slotJet t h v k)) <
      aLength p ((prism p).R K) (((prism p).R K) ⧸ slotJet t h v k) := by
  let _ : Module.Finite (prism p).A ((prism p).R K) := slot_finite (prism p) K
  have hlt : slotJet t h v k < slotJet s g u j ⊔ slotJet t h v k :=
    lt_of_le_not_ge le_sup_right (fun hf => hn (le_sup_left.trans hf))
  exact strict_quotient hlt (Submodule.FG.sup (jet_fg s g u j) (jet_fg t h v k))
    (jet_refined t h hv k)

/-- The quotient by the sum has full target length exactly when the
source ideal is contained in the target. No probe comparison assumed. -/
theorem length_test (s : ℤ) (g : Fontaine.Branch p K) (t : ℤ) (h : Fontaine.Branch p K)
    (v : Tilt p) (hv : v ≠ 0) (u : Tilt p) (j k : ℕ) :
    aLength p ((prism p).R K) (((prism p).R K) ⧸ (slotJet s g u j ⊔ slotJet t h v k)) = (k:ℝ) * nu p v ↔
      slotJet s g u j ≤ slotJet t h v k := by
  have hh := length_of_refinement p ((prism p).R K) _ k v (jet_refined t h hv k)
  rw [← hh]
  exact ⟨fun he => Classical.byContradiction fun hn => (strict_drop s g t h hv hn).ne he,
    fun hi => by rw [sup_eq_right.mpr hi]⟩

end
end Erdos366.Jets
