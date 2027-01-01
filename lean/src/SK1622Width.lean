import SK1575End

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
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.UniformStep (width)
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open Real Asymptotics
open scoped BigOperators NumberField
set_option maxHeartbeats 850000
set_option maxRecDepth 13000

theorem poly1622 (C : ℝ) :
    ∀ᶠ G : ℕ in atTop, C ≤ (G:ℝ) ∧ C * (log G)^9 ≤ (G:ℝ) := by
  have hl : (fun G : ℕ => (log G)^9) =o[atTop] (fun G => (G:ℝ)) := by
    have small := (isLittleO_log_rpow_rpow_atTop ((9:ℕ):ℝ) (zero_lt_one : (0:ℝ) < 1)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def,Real.rpow_natCast,Real.rpow_one] using small
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C),
    (hl.const_mul_left C).def zero_lt_one] with G hc hb
  simp only [one_mul, Real.norm_eq_abs, Nat.abs_cast] at hb
  exact ⟨hc,(le_abs_self _).trans hb⟩

theorem sum1622 {A : Type} (R : List A) (f : A → ℝ) (H : ℝ)
    (h : ∀ r ∈ R, f r ≤ H) : (R.map f).sum ≤ (R.length : ℝ)*H := by
  induction R with
  | nil => simp
  | cons a R ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_*H)]
    exact add_le_add (h a (List.mem_cons_self)) (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

omit [IsGalois ℚ E] [Fintype L] in
theorem history1622 {k u : ℕ} (B : Board L E G k u) (s : Signs G k) (j : Picks G)
    (t : Fin (lengthOf B) → ℝ) {C : ℝ} (hc : 1 ≤ C) (caps : Caps B C)
    (hCG : C ≤ (G:ℝ)) (htop : top k (log G) ≤ (G:ℝ)) (N : ℕ) (hn : N ≤ G) :
    (((initial B s j N).map (Erdos366.Phases.shift t)).map width).sum ≤ (G:ℝ)^3 := by
  have pre := before_level B s j t hc caps N hn
  rw [List.map_map]
  refine (sum1622 _ _ (G:ℝ) ?_).trans ?_
  · intro z hz
    rw [Function.comp_apply,Erdos366.Phases.width_shift]
    exact (pre.2 z hz).2.2.2.2.trans htop
  · have hs : ((initial B s j N).length : ℝ) ≤ (G:ℝ)*(G:ℝ) :=
      pre.1.trans (mul_le_mul hCG (Nat.cast_le.mpr hn) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [pow_succ,sq]
    exact mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)

theorem absorb1622 {X G₀ : ℝ} (hg : 2 ≤ G₀)
    (hX : X ≤ G₀^3) : X + G₀^(1/8:ℝ) ≤ G₀^4 := by
  have h1 : 1 ≤ G₀ := (by norm_num : (1:ℝ) ≤ 2).trans hg
  have hpow : G₀^(1/8:ℝ) ≤ G₀^3 := by
    rw [← Real.rpow_natCast G₀ 3]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  calc
    _ ≤ G₀^3 + G₀^3 := add_le_add hX hpow
    _ = G₀^3 * 2 := (mul_two _).symm
    _ ≤ G₀^3 * G₀ := mul_le_mul_of_nonneg_left hg (pow_nonneg (zero_le_one.trans h1) _)
    _ = _ := (pow_succ _ 3).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.poly1622
#print axioms Erdos366.Skeleton.Neutral.sum1622
#print axioms Erdos366.Skeleton.Neutral.history1622
#print axioms Erdos366.Skeleton.Neutral.absorb1622
