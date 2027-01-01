import SK1525End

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

theorem sqrt1732 : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (n*n)] with G hG
  change n ≤ Nat.sqrt G
  by_contra! h
  have h₁ : G < (Nat.sqrt G+1)*(Nat.sqrt G+1) := Nat.lt_succ_sqrt G
  exact h₁.not_ge ((Nat.mul_le_mul h h).trans hG)

theorem room1732 (N : ℕ) :
    ∀ᶠ G : ℕ in atTop, let k := Nat.sqrt G
    (k:ℝ)^6 ≤ (G:ℝ)^3 ∧ (G:ℝ)^3 + log 2 ≤ 128 * (k:ℝ)^6 ∧
      2 * ((G:ℝ)^2 * (N:ℝ)) * grain k ≤ log 2 := by
  filter_upwards [sqrt1732.eventually (eventually_ge_atTop 1),
    sqrt1732.eventually (log_large 6),sqrt1732.eventually
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
        (eventually_ge_atTop (16 * (N:ℝ) / log 2)))] with G hk hl hb
  let k := Nat.sqrt G
  change 1 ≤ k at hk
  change 6 ≤ log k at hl
  change 16 * (N:ℝ) / log 2 ≤ k at hb
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₀ := zero_lt_one.trans_le h₁
  have low : (k:ℝ)^2 ≤ G := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le G
  have high : (G:ℝ) ≤ 4 * (k:ℝ)^2 := by
    have ht : G < (k+1)*(k+1) := Nat.lt_succ_sqrt G
    have hr : (G:ℝ) ≤ (k+1:ℝ)*(k+1:ℝ) := by exact_mod_cast ht.le
    nlinarith only [hr,h₁]
  have hp : 0 < log 2 := log_pos (by norm_num)
  refine ⟨?_,?_,?_⟩
  · have le := pow_le_pow_left₀ (sq_nonneg _) low 3
    rwa [← pow_mul] at le
  · have le := pow_le_pow_left₀ (Nat.cast_nonneg _) high 3
    have log2 : log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    change (G:ℝ)^3 + log 2 ≤ 128 * (k:ℝ)^6
    linarith only [le,log2,show 1 ≤ (k:ℝ)^6 from one_le_pow₀ h₁]
  · have hlog : 1 ≤ log k := le_trans (by norm_num) hl
    have B := pad_budget (P:= -298) h₀ hlog (by norm_num; exact hl)
    rw [zero_add,show (-298:ℝ)+301 = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at B
    have gh : 0 < grain k := exp_pos _
    calc
      _ ≤ 2 * ((4*(k:ℝ)^2)^2 * (N:ℝ)) * pad k :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) high 2) (by positivity))
          (by norm_num)) (grain_le hlog) gh.le (by positivity)
      _ = 16 * (N:ℝ) * (k:ℝ)^2 * ((k:ℝ)^2 * (2 * pad k)) := by ring
      _ ≤ 16 * (N:ℝ) * (k:ℝ)^2 * (1 / (k:ℝ)^3) :=
        mul_le_mul_of_nonneg_left B (by positivity)
      _ = 16 * (N:ℝ) / k := by field_simp
      _ ≤ log 2 := (div_le_iff₀ h₀).mpr ((div_le_iff₀ hp).mp hb |>.trans_eq (mul_comm _ _))

theorem primes1732 (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ) (N : ℕ)
    (primes : PrincipalIntervals) (hi : Imaginary E) (hp : splitSequence E pr p₀) :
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
    (pp i).2.2.2.2.2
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
#print axioms Erdos366.Skeleton.Neutral.sqrt1732
#print axioms Erdos366.Skeleton.Neutral.room1732
#print axioms Erdos366.Skeleton.Neutral.primes1732
