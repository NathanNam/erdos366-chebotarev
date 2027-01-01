import SK1849End
import SK1848End
import CZ12Orbit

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


open Erdos366.QuotientTerm
open Erdos366.RunFactors Erdos366.DigitPrice Erdos366.BatchGate Erdos366.SplitDigits
open Erdos366.DigitLifts Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.UniformStep
open scoped NumberField

theorem singleton1850 {p e : ℕ} [Fact p.Prime]
    (order : Fin e ≃ Gal(E/ℚ)) (sp : Split E p) (l : L) (g : Gal(E/ℚ)) :
    ∃ (m : Fin e → L → Section1817 E) (w : Fin e ≃ PPlace E p),
      (∀ b, (∏ i, ((m i b).value : E)) = if b = l then (p:E) else 1) ∧
      (∀ i b (σ : E →+* ℂ), ‖σ ((m i b).value : E)‖ ≤ Real.exp (Real.log p)) ∧
      (∀ i b (σ τ : E →+* ℂ), ‖σ ((m i b).value : E)‖ = ‖τ ((m i b).value : E)‖) ∧
      ∀ {G : ℕ} (r : Fin e → Entry L E),
        (∀ i, (r i).leaf = l) → (∀ i, (r i).aut = g) →
        (∀ i, width (r i) ≤ Real.log p) → (∀ i, Real.log p ≤ width (r i) + grain G) →
        ∀ i : Fin e,
          (∃ hv : Split E (w i).val.resPrime.val,
            Placed G (w i).val.resPrime.val [r i] ∧
            ∀ b, ready1817 hv (over (w i).val) (used [r i] b) (m i b)) ∧
          ∀ {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
            (F : Update1843 G δ tag I t), (∀ b q, Safe1842 b q → Added1837 b q (F b q)) →
            ∀ Q : ℕ → Frame G δ Unit tag I t, (∀ j : Fin e, Q (j.val+1) = F (m j) (Q j.val)) →
              Cleared1837 (m i) [r i] (w i).val (Q i.val) ∧
              Added1837 (m i) (Q i.val) (Q (i.val+1)) := by
  let v : PPlace E p := Classical.ofNonempty
  let w := order.trans (Equiv.ofBijective (position v g) (position_bijective sp v g))
  obtain ⟨D,_,code⟩ := packet1846 w g sp
  have he : 0 < e := Nat.zero_lt_of_lt (order.symm 1).isLt
  refine ⟨fun i => at1844 l (component1846 D i),w,total1848 he D l,
    fun i b σ => size1848 D l b i le_rfl σ,fun i b σ τ => balance1848 D l b i σ τ,?_⟩
  intro G r leaf aut lo hi i
  constructor
  · have active : ready1817 sp (w i) {(r i).aut} (component1846 D i) := by
      rw [aut]
      exact (code i).1
    obtain ⟨pl,hr⟩ := read_single1844 sp (w i) (r i) active (lo i) (hi i)
    rw [leaf i] at hr
    exact placed1849 (w i) sp pl hr
  · intro δ tag I t F valid Q step
    exact (common1849 (δ := δ) (tag := tag) (I := I) (t := t)
      code l r leaf aut lo hi i).2 F valid Q step

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.singleton1850
