import SK1805End
import SK1524End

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


open Erdos366.BatchGate Erdos366.Skeleton.Prime
open Erdos366.UniformStep (grain)
open Real
open scoped NumberField
set_option maxHeartbeats 650000
omit [IsGalois ℚ E]

def selected1807 (F : Type) [Field F] [NumberField F] (G : ℕ) (u : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊exp u⌋₊ ⌊exp u * exp (grain G)⌋₊).filter (fun p => p.Prime ∧ Split F p)

theorem extract1807 (u : ℝ) (h : 0 < ∑ p ∈ selected1807 E G u, log (p:ℝ)) :
    ∃ p : ℕ, p.Prime ∧ Split E p ∧ u < log (p:ℝ) ∧ log (p:ℝ) ≤ u + grain G := by
  have ne : (selected1807 E G u).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at h
    exact lt_irrefl _ h
  obtain ⟨p,hp⟩ := ne
  obtain ⟨inside,prime,split⟩ := Finset.mem_filter.mp hp
  obtain ⟨hl,hh⟩ := Finset.mem_Ioc.mp inside
  have h₁ : exp u < (p:ℝ) := (Nat.floor_lt (exp_pos u).le).mp hl
  have h₂ : (p:ℝ) ≤ exp u * exp (grain G) := (Nat.le_floor_iff (by positivity)).mp hh
  have pos := (exp_pos u).trans h₁
  refine ⟨p,prime,split,(lt_log_iff_exp_lt pos).mpr h₁,?_⟩
  rwa [log_le_iff_le_exp pos,exp_add]

theorem avoid1807 {P : Finset ℕ} {p₀ : ℕ → ℕ} (h : Auxiliary E P p₀)
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ G : ℕ in atTop, ∀ u : ℝ,
      (a * (log G)^8 ≤ u ∨ a * (G:ℝ)^6 ≤ u) →
      ∀ p : ℕ, u ≤ log (p:ℝ) → p ∉ P ∧ p ≠ p₀ G := by
  let M := ∑ p ∈ P, |log (p:ℝ)|
  filter_upwards [scales1805 a 1 M ha one_pos,h.1.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    Erdos366.UniformStep.log_large 1] with G big ratio high
  intro u hu p hp
  obtain ⟨hm,hl,_⟩ := big u hu
  have pos : 0 < log G := lt_of_lt_of_le zero_lt_one high
  have aux : log (p₀ G) < 2 * (log G)^3 := (div_lt_iff₀ (by positivity : 0 < (log G)^3)).mp ratio
  refine ⟨fun mem => ?_,?_⟩
  · have bound : log p ≤ M := (le_abs_self _).trans
      (Finset.single_le_sum (f:=fun z : ℕ => |log (z:ℝ)|) (fun _ _ => abs_nonneg _) mem)
    exact hm.not_ge (hp.trans bound)
  · intro eq
    subst p
    exact hp.not_gt (aux.trans hl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.selected1807
#print axioms Erdos366.Skeleton.Neutral.extract1807
#print axioms Erdos366.Skeleton.Neutral.avoid1807
