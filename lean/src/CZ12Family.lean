import CZ12Choice
import CZ12Single

namespace Erdos366.RunFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

open Erdos366.RegisterGate Erdos366.MarkerGate Erdos366.LeafScale
open Erdos366.UniformStep Erdos366.SourceCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Cone.Proof
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.ProbeCalculus
variable {β : Type} {G : ℕ} {V : ℝ}

/-- Supply the arithmetic of every single-piece addition. The entries
are indexed in their given order, so there is no reordering of bands. -/
theorem single_run [IsGalois ℚ E] [Fact p.Prime] {ι : Type} [Fintype ι]
    (order : ι ≃ Gal(E/ℚ)) (v : PPlace E p) (sp : Split E p)
    (l : β) (g : Gal(E/ℚ)) (pr : (primeAt v g).IsPrincipal)
    (r : ι → Entry β E) (leaf : ∀ j, (r j).leaf = l) (aut : ∀ j, (r j).aut = g)
    (low : ∀ j, width (r j) ≤ Real.log p)
    (high : ∀ j, Real.log p ≤ width (r j) + grain G)
    (hv : Real.log p + budget E ≤ V) :
    ∃ (m : ι → β → Multiplier E) (w : ι ≃ PPlace E p) (z : ℤ),
      z.natAbs = p ∧
      (∀ j, Slot G V p [r j] (m j)) ∧
      (∀ j i, Generates (w j) (used [r j] i) (m j i)) ∧
      (∀ j i, i ≠ l → (m j i).value = 1) ∧
      (∀ j (σ : E →+* ℂ), |Real.log ‖σ (m j l).value‖ - center E p| ≤
        (Module.finrank ℚ E:ℝ) * budget E) ∧
      ∀ i, ∏ j, ((m j i).value : E) = if i = l then (z:E) else 1 := by
  obtain ⟨a,w,b,_,hn,_,_,gen,est,prod⟩ := coordinated order v sp g pr
  have hp : Real.log p ≤ V := (le_add_of_nonneg_right (budget_nonneg E)).trans hv
  have h0 := (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).one_le)).trans hp
  refine ⟨fun j => atLeaf l (b j),w,Algebra.norm ℤ a.value,hn,?_,?_,?_,?_,?_⟩
  · intro j
    exact single_slot sp (gen j) (r j) (leaf j) (aut j) (low j) (high j)
      (fun σ => (est j σ).1.trans ((add_le_add_left (center_le (E:=E) (p:=p)) _).trans hv)) h0 hp
  · intro j i
    by_cases h : i = l
    · simpa [used_single,leaf,aut,atLeaf,h] using gen j
    · simp [used_single,leaf,atLeaf,h,Generates]
  · intro j i h
    simp [atLeaf,h]
  · intro j σ
    simpa [atLeaf] using (est j σ).2
  · intro i
    by_cases h : i = l
    · simpa only [atLeaf,ite_eq_left h] using prod
    · simp [atLeaf,h]

end
end Erdos366.RunFactors
