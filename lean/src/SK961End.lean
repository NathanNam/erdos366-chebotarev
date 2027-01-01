import SK950End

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


open Real Sensor Profile Finset
variable {D : Type} [Fintype D] {N : ℕ}
variable (l w : Fin (N+1) → D → ℝ) (h : Fin N → D → ℝ)
  (a : Fin (N+1) → ℝ) {R r₀ H r B : ℝ}
set_option maxHeartbeats 7200000
set_option maxRecDepth 36000

def height961 (j : Fin (N+1)) (i : D) : ℝ :=
  Fin.lastCases (motive:=fun _ => ℝ) (a (Fin.last N)) (fun k => h k i) j

def before961 (H : ℝ) : Fin (N+1) → ℝ := Fin.cases (motive:=fun _ => ℝ) H (fun k => a k.castSucc)

theorem low961 (hr : 0 < R) (h₀ : 0 < r₀) (he : r₀ ≤ r)
    (hB : R * Fintype.card D / r₀ ≤ B) (i : D) (u : D → ℝ) (t : ℝ) :
    t ≤ low936 u R r₀ t i r ∧ low936 u R r₀ t i r ≤ t+B := by
  have hpos := h₀.trans_le he
  rw [low936,ite_eq_left he]
  exact ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg hr.le (rankBounds933 u i).1) hpos.le),
    add_le_add le_rfl ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rankBounds933 u i).2 hr.le) hpos.le).trans
      ((div_le_div_of_nonneg_left (by positivity) h₀ he).trans hB))⟩

theorem sandwich961 (hr : 0 < R) (h₀ : 0 < r₀) (he : r₀ ≤ r) (hh : 0 ≤ H)
    (ha : ∀ j, 0 ≤ a j) (hm : ∀ k i, h k i ≤ a k.castSucc + B)
    (hB : R * Fintype.card D / r₀ ≤ B) (j : Fin (N+1)) (i : D) :
    (before961 a H j ≤ target949 l a R r₀ H j i r ∧
      target949 l a R r₀ H j i r ≤ before961 a H j + B) ∧
    (a j ≤ lower949 l w h a R r₀ j i r ∧
      lower949 l w h a R r₀ j i r ≤ a j+B) := by
  have hb : 0 ≤ B := le_trans (by positivity) hB
  constructor
  · unfold target949 before961
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cases_zero,Fin.cases_zero,rise,ite_eq_left (show r ∈ Set.Ici r₀ from he),
        max_eq_right hh]
      exact ⟨le_rfl,le_add_of_nonneg_right hb⟩
    | succ j =>
      rw [Fin.cases_succ,Fin.cases_succ]
      exact low961 hr h₀ he hB i _ _
  unfold lower949
  cases j using Fin.lastCases with
  | last =>
    rw [Fin.lastCases_last,rise,ite_eq_left (show r ∈ Set.Ici r₀ from he),max_eq_right (ha _)]
    exact ⟨le_rfl,le_add_of_nonneg_right hb⟩
  | cast j =>
    rw [Fin.lastCases_castSucc,supplied939]
    have hx := low961 hr h₀ he hB i (l j.succ) (a j.castSucc)
    refine ⟨hx.1.trans (le_max_left ..),max_le hx.2 ?_⟩
    unfold extra938 rise
    split
    · exact max_le (add_nonneg (ha _) hb) (hm j i)
    exact add_nonneg (ha _) hb

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.height961
#print axioms Erdos366.Skeleton.Neutral.before961
#print axioms Erdos366.Skeleton.Neutral.low961
#print axioms Erdos366.Skeleton.Neutral.sandwich961
