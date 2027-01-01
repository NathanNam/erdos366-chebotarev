import SK474End
import SK439End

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


open WindowPrice Finset
open scoped BigOperators
variable {K X J : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Fintype J] (P : WindowPrice.Mux K A J (Fin 2) N)
set_option maxHeartbeats 430000
set_option maxRecDepth 16000

abbrev Charts480 (N : ℕ) := (Fin 2 → Fin (N+1) → ℝ) × (Fin N → ℝ)
def high480 (a : ℝ) := (1-a^2)/(1+a^2)
def mix480 (a : ℝ) := 2*a/(1+a^2)
def factor480 (s : Charts480 N) (i : Fin 2) (j : Fin N) : ℂ :=
  ((s.1 i j.castSucc : ℂ) * (high480 (s.2 j) : ℂ))⁻¹

def row480 (s : Charts480 N) (φ : K →+* ℂ) (a : J → X) :=
  ((‖(s.1 0 (Fin.last N) : ℂ)‖⁻¹)^2 + (‖(s.1 1 (Fin.last N) : ℂ)‖⁻¹)^2)/2 +
    ∑ j : Fin N, entry464 (φ ((P.win 0).x (a (P.page 0 j)) : K))
      (φ ((P.win 1).x (a (P.page 1 j)) : K)) (factor480 s 0 j)
      (factor480 s 1 j) (mix480 (s.2 j) : ℂ)

def value480 (s : Charts480 N) (κ : ℝ) (C : Fin 2 → ℝ) :=
  κ * (𝔼 φ, 𝔼 a, row480 P s φ a) -
    κ * ∑ i, charge439 P C s.1 (fun j => high480 (s.2 j)) i

theorem highpos480 {a : ℝ} (ha : |a| < 1) : 0 < high480 a := by
  obtain ⟨l,h⟩ := abs_lt.mp ha
  exact div_pos (by nlinarith) (by positivity)

variable (s : Charts480 N) (hq : ∀ i j, 0 < s.1 i j) (hu : ∀ j, |s.2 j| < 1)

theorem highcont480 (j : Fin N) :
    ContinuousAt (fun t : Charts480 N => high480 (t.2 j)) s := by
  unfold high480
  fun_prop (disch := positivity)

include hq hu in
theorem factorcont480 (i : Fin 2) (j : Fin N) :
    ContinuousAt (fun t => factor480 t i j) s := by
  have hn : (s.1 i j.castSucc : ℂ) * (high480 (s.2 j) : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (hq i _).ne') (by exact_mod_cast (highpos480 (hu j)).ne')
  have h := highcont480 s j
  unfold factor480
  fun_prop (disch := exact hn)

include hq hu in
omit [NumberField K] [Fintype X] [Fintype J] in
theorem rowcont480 (φ : K →+* ℂ) (a : J → X) :
    ContinuousAt (fun t => row480 P t φ a) s := by
  have hf := factorcont480 s hq hu
  have h (i) : ‖(s.1 i (Fin.last N) : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (by exact_mod_cast (hq i _).ne')
  have hl (i) : ContinuousAt (fun t : Charts480 N => ‖(t.1 i (Fin.last N) : ℂ)‖⁻¹) s := by
    exact ((Complex.continuous_ofReal.comp (by fun_prop :
      Continuous (fun t : Charts480 N => t.1 i (Fin.last N)))).continuousAt.norm).inv₀ (h i)
  have hm (j : Fin N) : ContinuousAt (fun t : Charts480 N => (mix480 (t.2 j) : ℂ)) s := by
    have hh : ContinuousAt (fun t : Charts480 N => mix480 (t.2 j)) s := by
      unfold mix480
      fun_prop (disch := positivity)
    exact Complex.continuous_ofReal.continuousAt.comp hh
  have he (x y : ℂ) : Continuous (fun t : ℂ × ℂ × ℂ => entry464 x y t.1 t.2.1 t.2.2) := by
    unfold entry464
    fun_prop
  let f (j : Fin N) (t : Charts480 N) := entry464 (φ ((P.win 0).x (a (P.page 0 j)) : K))
      (φ ((P.win 1).x (a (P.page 1 j)) : K)) (factor480 t 0 j)
      (factor480 t 1 j) (mix480 (t.2 j) : ℂ)
  have hF (j) : ContinuousAt (f j) s := by
    let x := φ ((P.win 0).x (a (P.page 0 j)) : K)
    let y := φ ((P.win 1).x (a (P.page 1 j)) : K)
    have hprod := (hf 0 j).prodMk ((hf 1 j).prodMk (hm j))
    have hx := (he x y).continuousAt.comp hprod
    exact hx
  have hsum : ContinuousAt (fun t => ∑ j, f j t) s :=
    tendsto_finsetSum univ (fun j _ => (hF j).tendsto)
  have hp := (((hl 0).pow 2).add ((hl 1).pow 2)).div_const 2
  exact hp.add hsum

include hq hu in
theorem valuecont480 (κ : ℝ) (C : Fin 2 → ℝ) :
    ContinuousAt (fun t => value480 P t κ C) s := by
  have hr := rowcont480 P s hq hu
  have ht := highcont480 s
  have hn (i j) := (hq i j).ne'
  have hm (j) := (highpos480 (hu j)).ne'
  simp only [value480,expect_eq_sum_div_card,charge439]
  fun_prop (disch := first | apply hn | apply hm | positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Charts480
#print axioms Erdos366.Skeleton.Neutral.high480
#print axioms Erdos366.Skeleton.Neutral.mix480
#print axioms Erdos366.Skeleton.Neutral.factor480
#print axioms Erdos366.Skeleton.Neutral.row480
#print axioms Erdos366.Skeleton.Neutral.value480
#print axioms Erdos366.Skeleton.Neutral.highpos480
#print axioms Erdos366.Skeleton.Neutral.highcont480
#print axioms Erdos366.Skeleton.Neutral.factorcont480
#print axioms Erdos366.Skeleton.Neutral.rowcont480
#print axioms Erdos366.Skeleton.Neutral.valuecont480
