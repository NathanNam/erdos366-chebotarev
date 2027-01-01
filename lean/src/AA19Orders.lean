import AA19Incidence

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.Flag Erdos366.Bands
open Erdos366.Columns Erdos366.Diagonal
variable [Fintype β] [Fintype γ] (A : Family p β) (pad : Bool) (c : ℝ → γ)
    {E : Type} [Field E] [NumberField E] {m : ℕ}

def mass (A : Family p β) (q : β → ℕ) (t : ℝ) : ℝ :=
  ∑ j, (A.active j).indicator (fun _ => (q j : ℝ)) t

/-- Recover every original summand, including at endpoints. -/
theorem pull_summand (j : β) (f : ℝ → ℝ) (t : ℝ) :
    (∑ z ∈ fiber A pad γ j, (original c z).indicator f t) = (A.active j).indicator f t := by
  by_cases ht : t ∈ A.active j
  · obtain ⟨z,hj,hz⟩ := occurrence_exists c pad ht
    have hmem : z ∈ fiber A pad γ j := (incidence A pad j z).mpr ⟨Finset.mem_univ _,hj⟩
    rw [Finset.sum_eq_single_of_mem z hmem,indicator_of_mem hz,indicator_of_mem ht]
    intro y hy hne
    exact indicator_of_notMem (fun h => hne
      (occurrence_unique c (((incidence A pad _ _).mp hy).2.trans hj.symm) h hz)) _
  · rw [indicator_of_notMem ht]
    refine Finset.sum_eq_zero fun z hz => indicator_of_notMem (fun h => ht ?_) _
    rw [← ((incidence A pad j z).mp hz).2]
    exact original_sub c _ h

theorem sum_visits (q : β → ℕ) (t : ℝ) :
    (∑ z : Visit A pad γ, (original c z).indicator (fun _ => (q (label z):ℝ)) t) =
      mass A q t := by
  rw [← Finset.sum_fiberwise _ label,mass]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ (pull_summand A pad c j (fun _ => (q j:ℝ)) t)
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [(Finset.mem_filter.mp hz).2]

def slot (g : β → Fontaine.Branch p E) (i : Cell A pad γ) (z : i.val) :
    Layer.Slot p E := (z.val.1,g z.val.2)

def entries {V : Type} (x : β → V) (i : Cell A pad γ) (z : i.val) : V := x z.val.2

omit [NumberField E] in
theorem original_orders (g : β → Fontaine.Branch p E) (q : β → ℕ) :
    qtot (slot (γ := γ) A pad g) (entries A pad q) (piece c) = mass A q := by
  funext t
  have h := sum_visits A pad c q t
  rw [Fintype.sum_sigma] at h
  exact h

omit [NumberField E] in
theorem original_mass (hc : ∀ y, MeasurableSet {u | c u = y})
    (g : β → Fontaine.Branch p E) (q : β → ℕ) :
    (∫ t : ℝ, mass A q t / t^2) =
      ∑ i : Cell A pad γ, Bands.originalOrders (slot A pad g i) (entries A pad q i) (piece c i) := by
  rw [← original_orders A pad c g q]
  exact total_orders _ _ _ (fun _ => band_piece hc _)

end
end Erdos366.Cells
