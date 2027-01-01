import SK1816End
import SK1819End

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


open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.RunFactors
open Erdos366.DigitPrice Erdos366.DigitLifts
open scoped NumberField
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
omit [IsGalois ℚ E]

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
  (sp : Split E p) (w : ι ≃ PPlace E p) (g : Gal(E/ℚ))

def row1820 (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [NumberField E]
    (s : Finset ι) : Multiplier E :=
  if s = ∅ then rational E p (Fact.out : p.Prime).pos else ⟨1,one_ne_zero⟩

def domain1820 (D : ι → ZMod p → 𝓞 E) (s : Finset ι) {n : ℕ}
    (L : Set (Fin n → 𝓞 E)) : Set (Fin n → 𝓞 E) :=
  if s = ∅ then L else {z | ∃ x ∈ L, ∃ a : Fin n → ι → ZMod p,
    ∀ k, z k = prefix1816 D s (x k) (a k)}

theorem all1820 :
    ∃ D : ι → ZMod p → 𝓞 E, (∀ i, D i 0 = 0) ∧
      ∀ (s : Finset ι) (i : ι), i ∉ s →
        let m := single1819 (row1820 p E s) (D i)
        ready1817 sp (w i) {g} m ∧ Real.log (Fintype.card m.A) = Real.log p ∧
        ∀ {n : ℕ} (L : Set (Fin n → 𝓞 E)),
          clear1817 sp (w i) {g} m (domain1820 D s L) ∧
          Function.Injective (combine1817 m (domain1820 D s L)) ∧
          Set.range (combine1817 m (domain1820 D s L)) = domain1820 D (insert i s) L := by
  obtain ⟨D,hz,read,bound⟩ := sections1815 sp w g
  refine ⟨D,hz,?_⟩
  intro s i hi m
  have dv : (row1820 p E s).value ∣ (p : 𝓞 E) := by
    unfold row1820
    split
    · exact dvd_refl _
    · exact one_dvd _
  have hm : ready1817 sp (w i) {g} m :=
    local1819 sp (w i) g _ (D i) dv (fun a => by simpa using read i i a) (bound i)
  refine ⟨hm,by simpa using card1817 sp (w i) {g} m hm,?_⟩
  intro n L
  have clear : clear1817 sp (w i) {g} m (domain1820 D s L) := by
    unfold m row1820 domain1820
    by_cases h : s = ∅
    · rw [ite_eq_left h,ite_eq_left h]
      exact initial1819 sp (w i) g _ _
    rw [ite_eq_right h,ite_eq_right h]
    apply later1819
    rintro z ⟨x,_,a,ha⟩ k
    rw [ha,read1816 sp w g D read,ite_eq_right hi]
  refine ⟨clear,inject1817 sp (w i) {g} m hm _ clear,?_⟩
  let state := fun (x : Fin n → 𝓞 E) (a : Fin n → ι → ZMod p) (k : Fin n) =>
    if s = ∅ then x k else prefix1816 D s (x k) (a k)
  have representation (z : Fin n → 𝓞 E) :
      z ∈ domain1820 D s L ↔ ∃ x ∈ L, ∃ a, z = state x a := by
    by_cases h : s = ∅
    · simp [domain1820,state,h]
    simp only [domain1820,ite_eq_right h,Set.mem_ofPred_eq,state,funext_iff]
  have step (x : Fin n → 𝓞 E) (a : Fin n → ι → ZMod p) (k : Fin n) :
      m.value * state x a k + D i (a k i) = prefix1816 D (insert i s) (x k) (a k) := by
    by_cases h : s = ∅
    · simp [state,h,m,row1820,single1819,rational,prefix1816]
    · simp only [state,m,row1820,ite_eq_right h,single1819,prefix1816,Finset.sum_insert hi]
      ring
  have ne : insert i s ≠ ∅ := Finset.insert_ne_empty _ _
  ext z
  rw [show domain1820 D (insert i s) L = _ from ite_eq_right ne]
  constructor
  · rintro ⟨⟨y,b⟩,rfl⟩
    obtain ⟨x,hx,a,ha⟩ := (representation _).mp y.property
    let a' : Fin n → ι → ZMod p := fun k j => if j = i then (b k : ZMod p) else a k j
    refine ⟨x,hx,a',fun k => ?_⟩
    have e : state x a k = state x a' k := by
      unfold state
      split
      · rfl
      · exact (unique1816 sp w g D read s _ _ _ _).mpr
          ⟨rfl,fun j hj => (ite_eq_right (show j ≠ i from fun h => hi (h ▸ hj))).symm⟩
    change m.value * y.val k + D i (b k) = _
    rw [ha,e,← step x a' k]
    rw [show a' k i = b k from ite_eq_left rfl]
  · rintro ⟨x,hx,a,hz'⟩
    have mem := (representation _).mpr ⟨x,hx,a,rfl⟩
    refine ⟨(⟨state x a,mem⟩,fun k => a k i),funext fun k => ?_⟩
    exact (step x a k).trans (hz' k).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.row1820
#print axioms Erdos366.Skeleton.Neutral.domain1820
#print axioms Erdos366.Skeleton.Neutral.all1820
