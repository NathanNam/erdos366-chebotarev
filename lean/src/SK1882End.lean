import SK1876End
import SK1732End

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


open Erdos366.BatchGate Erdos366.SingleRuns Erdos366.Phases Erdos366.SplitDigits
open Erdos366.UniformStep (grain pad grain_le pad_budget log_large)
open Erdos366.Skeleton.Prime
open Real
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

theorem primes1882 (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ) (N : ℕ)
    (primes : SplitIntervals1876) (hi : Imaginary E) (hp : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, ∃ q : Fin (G^2) → Fin N → ℕ,
      (∀ j, admissiblePrimes E G (q j)) ∧
      Function.Injective (fun u : Fin (G^2) × Fin N => q u.1 u.2) := by
  have src := primes E hi (primes1514 pr)
    (fun u hu => by obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hu; exact p.property)
    p₀ (auxiliary1525 pr p₀ hp) 1 128 zero_lt_one (by norm_num)
  filter_upwards [room1732 N,sqrt1732.eventually src] with G h srcG
  let k := Nat.sqrt G
  let A := Fin (G^2) × Fin N
  let e := Fintype.equivFin A
  let u (i : A) := (G:ℝ)^3 + 2 * ((e i).val:ℝ) * grain k
  have hg : 0 < grain k := exp_pos _
  have hl (i : A) : (G:ℝ)^3 ≤ u i := le_add_of_nonneg_right (by positivity)
  have hu (i : A) : u i + grain k ≤ (G:ℝ)^3 + log 2 := by
    have hi' : (e i).val + 1 ≤ G^2*N := by
      simpa [A,Fintype.card_prod] using Nat.succ_le_of_lt (e i).isLt
    have hreal : ((e i).val:ℝ) + 1 ≤ (G:ℝ)^2 * N := by exact_mod_cast hi'
    have bound := mul_le_mul_of_nonneg_right hreal hg.le
    unfold u
    have budget : 2*((G:ℝ)^2*(N:ℝ))*grain k ≤ log 2 := h.2.2
    linarith only [bound,hg,budget]
  have bands (i : A) : u i ∈ Set.Icc (1 * (k:ℝ)^6) (128 * (k:ℝ)^6) := by
    rw [one_mul]
    exact ⟨h.1.trans (hl i), (le_add_of_nonneg_right hg.le).trans ((hu i).trans h.2.1)⟩
  choose p pp using fun i : A => srcG (u i) (.inr (bands i))
  have pos (i : A) : 0 < (p i:ℝ) := Nat.cast_pos.mpr (pp i).1.pos
  have place (i : A) : u i ≤ log (p i) ∧ log (p i) ≤ u i + grain k :=
    (pp i).2.2.2.2
  have step (i j : A) (hij : e i < e j) : p i ≠ p j := by
    have hnat : (e i).val + 1 ≤ (e j).val := hij
    have hr : ((e i).val:ℝ) + 1 ≤ ((e j).val:ℝ) := by exact_mod_cast hnat
    have gap : u i + grain k < u j := by
      unfold u
      linarith only [mul_le_mul_of_nonneg_right hr hg.le,hg]
    have lt := (place i).2.trans_lt (gap.trans_le (place j).1)
    intro eq
    rw [eq] at lt
    exact lt_irrefl _ lt
  have inj : Function.Injective p := by
    intro i j he
    apply e.injective
    exact le_antisymm (le_of_not_gt fun lt => step j i lt he.symm)
      (le_of_not_gt fun lt => step i j lt he)
  refine ⟨fun j i => p (j,i),?_,inj⟩
  intro j
  refine ⟨fun i i' eq => congrArg Prod.snd (inj eq),fun i => ?_⟩
  have h₁ := (hl (j,i)).trans (place (j,i)).1
  have h₂ := (place (j,i)).2.trans (hu (j,i))
  refine ⟨(pp (j,i)).1,(pp (j,i)).2.2.2.1,?_,?_⟩
  · exact (exp_le_exp.mpr h₁).trans_eq (exp_log (pos _))
  · have le := exp_le_exp.mpr h₂
    rw [exp_log (pos (j,i)),exp_add,exp_log (show (0:ℝ) < 2 by norm_num),mul_comm] at le
    exact le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.primes1882
