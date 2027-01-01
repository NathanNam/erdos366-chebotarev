import VolScale

/-! A finite sum of logarithms of concrete normalized matrices equals
the exact metric defect. Include scalar-only levels and every embedding. -/
namespace Global366.SlotEnergy.Component.Inputs
open Finset GainLink.Packet Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {K P S L : Type} [Field K] [NumberField K] [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {x y : K}
variable (D : Inputs x y P S L n)

abbrev Active (g : Aut K) (u : ℝ) (k : ℕ) :=
  {i // k ≤ finalOrders D.scalar n g u i}

def raw (g : Aut K) (u : ℝ) (hu : 0 < u) (k : ℕ) (hk : 0 < k) :=
  minor (atLevel (fun j => counts D.marked j g u) D.flag.old k)
    (D.pair g u hu k hk) (fun j => readAt x y D.flag.c D.flag.d g j.val)

def normCut (g : Aut K) (u : ℝ) (hu : 0 < u) (k : ℕ) (hk : 0 < k) (τ : K →ₐ[ℚ] ℂ) :=
  normalized τ (D.raw g u hu k hk) (fun j => D.colPrice g τ j.val)

def inputDet (g : Aut K) (u : ℝ) (hu : 0 < u) (k : ℕ) (hk : 0 < k) :=
  rawDet D.flag.old x y D.flag.c D.flag.d g (fun j => counts D.marked j g u)
    (finalOrders D.scalar n g u) k (D.pair g u hu k hk)

theorem det_nonzero (g : Aut K) (u : ℝ) (hu : 0 < u) (k : ℕ) (hk : 0 < k) :
    D.inputDet g u hu k hk ≠ 0 :=
  (at_cut D.flag.form g u hu k hk (D.pair g u hu k hk)).1

theorem cut_log (g : Aut K) (u : ℝ) (hu : 0 < u) (k : ℕ) (hk : 0 < k) (τ : K →ₐ[ℚ] ℂ) :
    ln (D.normCut g u hu k hk τ) =
      Real.log ‖τ (D.inputDet g u hu k hk)‖ + D.atPrice g u k τ := by
  rw [atPrice_eq]
  exact scaled_log τ (D.raw g u hu k hk) _ (D.det_nonzero g u hu k hk)

def logMean (g : Aut K) (u : ℝ) (hu : 0 < u) (k : ℕ) (hk : 0 < k) :=
  (∑ τ, ln (D.normCut g u hu k hk τ)) / (Module.finrank ℚ K : ℝ)

theorem mean_eq (g : Aut K) (u : ℝ) (hu : 0 < u) (k : ℕ) (hk : 0 < k) :
    D.logMean g u hu k hk =
      RowSystem.avgLog (D.inputDet g u hu k hk) + D.cutPrice g u k := by
  simp only [logMean,cut_log,RowSystem.avgLog,cutPrice_eq,sum_add_distrib,add_div]

theorem slot_eq (he : Even n) (g : Aut K) (u : ℝ) (hu : 0 < u) :
    D.cost g u - GainLink.piece x y n g u =
      -∑ k ∈ range (D.maxOrder g u), D.logMean g u hu (k+1) (Nat.succ_pos _) := by
  rw [D.piece_cuts he g u hu,cost,dite_eq_left hu]
  simp only [mean_eq,sum_add_distrib,neg_add,sub_eq_add_neg]
  rfl

theorem left_pos (m : ℕ) (hm : m < D.mesh.N) : 0 < D.mesh.z m :=
  D.mesh.positive.trans_le (D.mesh.increasing.monotoneOn
    (Nat.zero_le _) hm.le (Nat.zero_le _))

end
end Global366.SlotEnergy.Component.Inputs
#print axioms Global366.SlotEnergy.Component.Inputs.det_nonzero
#print axioms Global366.SlotEnergy.Component.Inputs.cut_log
#print axioms Global366.SlotEnergy.Component.Inputs.slot_eq
