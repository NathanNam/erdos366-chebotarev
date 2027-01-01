import SK1846End
import SK1844End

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
omit [IsGalois ℚ E] [Fintype L]
variable {p : ℕ} {δ : 𝓞 E} {tag : L → Sector} {t : Tree L Unit}
  {I : Sector}

theorem scalar1848 {e : ℕ} [Fact p.Prime] (D : Fin e → ZMod p → 𝓞 E)
    (l b : L) (i : Fin e) :
    ((at1844 l (component1846 D i) b).value : E) =
      if b = l ∧ i.val = 0 then (p:E) else 1 := by
  have first : prior1846 e i.val = ∅ ↔ i.val = 0 := by
    constructor
    · intro h
      by_contra ne
      let j : Fin e := ⟨0,by omega⟩
      have mem : j ∈ prior1846 e i.val := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,show 0 < i.val by omega⟩
      rw [h] at mem
      exact Finset.notMem_empty _ mem
    · intro h
      rw [h,zero1846]
  by_cases hb : b = l
  · rw [at1844,ite_eq_left hb]
    change ((row1820 p E (prior1846 e i.val)).value : E) = _
    by_cases hi : i.val = 0
    · rw [row1820,ite_eq_left (first.mpr hi),ite_eq_left ⟨hb,hi⟩]
      change ((p : 𝓞 E) : E) = (p:E)
      rw [RingOfIntegers.coe_eq_algebraMap,map_natCast]
    rw [row1820,ite_eq_right (mt first.mp hi),ite_eq_right (fun h => hi h.2)]
    rfl
  rw [at1844,ite_eq_right hb,ite_eq_right (fun h => hb h.1)]
  rfl

theorem total1848 {e : ℕ} [Fact p.Prime] (he : 0 < e) (D : Fin e → ZMod p → 𝓞 E)
    (l b : L) :
    (∏ i, ((at1844 l (component1846 D i) b).value : E)) = if b = l then (p:E) else 1 := by
  let i : Fin e := ⟨0,he⟩
  rw [Finset.prod_eq_single i]
  · simp [scalar1848,i]
  · intro j _ hj
    rw [scalar1848,ite_eq_right]
    exact fun h => hj (Fin.ext h.2)
  · simp

theorem size1848 {e : ℕ} [Fact p.Prime] (D : Fin e → ZMod p → 𝓞 E)
    (l b : L) (i : Fin e) {V : ℝ} (hv : Real.log p ≤ V) (σ : E →+* ℂ) :
    ‖σ ((at1844 l (component1846 D i) b).value : E)‖ ≤ Real.exp V := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have h := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hp)).mp hv
  rw [scalar1848]
  split
  · simpa using h
  · simpa using hp.trans h

theorem balance1848 {e : ℕ} [Fact p.Prime] (D : Fin e → ZMod p → 𝓞 E)
    (l b : L) (i : Fin e) (σ τ : E →+* ℂ) :
    ‖σ ((at1844 l (component1846 D i) b).value : E)‖ =
    ‖τ ((at1844 l (component1846 D i) b).value : E)‖ := by
  rw [scalar1848]
  split <;> simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scalar1848
#print axioms Erdos366.Skeleton.Neutral.total1848
#print axioms Erdos366.Skeleton.Neutral.size1848
#print axioms Erdos366.Skeleton.Neutral.balance1848
