import SK1869End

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


open Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.RunFactors (Closing Singles Slot Frame)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns
open Erdos366.QuotientTerm Erdos366.DigitPrice Erdos366.DigitLifts
open scoped NumberField
variable {k e : ℕ} (B : Board L E G k e) (s : Fin (k+1))

open Module Erdos366.MarkerGate

variable (c : L → Section1817 E) (m : Block B s → Fin e → L → Section1817 E)


omit [IsGalois ℚ E] [Fintype L] in
theorem total1870
    (closing : ∀ l, log (Fintype.card (c l).A) =
      log (Fintype.card (Residue (c l).toMultiplier)))
    (blocks : ∀ b l, (∑ i, log (Fintype.card (m b i l).A)) =
      ∑ i, log (Fintype.card (Residue (m b i l).toMultiplier))) (l : L) :
    (∑ d, log (Fintype.card (insert1854 B s c m d l).A)) =
      ∑ d, log (Fintype.card (Residue (insert1854 B s c m d l).toMultiplier)) := by
  let f := fun d => log (Fintype.card (insert1854 B s c m d l).A)
  let h := fun d => log (Fintype.card (Residue (insert1854 B s c m d l).toMultiplier))
  change (∑ d, f d) = ∑ d, h d
  rw [← (index B s).sum_comp f,← (index B s).sum_comp h,Fintype.sum_option,
    Fintype.sum_option]
  congr 1
  · unfold f h
    rw [last1854,closing]
  · conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    rw [← (order1851 B).sum_comp (fun g => f (index B s (some (b,g)))),
        ← (order1851 B).sum_comp (fun g => h (index B s (some (b,g))))]
    change (∑ i, f (slot1851 B s b i)) = ∑ i, h (slot1851 B s b i)
    simpa only [f,h,some1854] using blocks b l

theorem level1870 (p : ℕ) (q : Block B s → ℕ)
    (hp : p.Prime) (near : ∀ b, near1852 B s b (q b))
    (hl : 1 ≤ log G) (big : B.C + 2 + Erdos366.RunFactors.budget E ≤ (log G)^8) :
    ∃ m : Steps B s → L → Section1817 E,
      (∀ l, ∃ z : ℤ, z ≠ 0 ∧ (∏ d, ((m d l).value : E)) = (z:E)) ∧
      (∀ (l : L),
        (∑ d, log (Fintype.card (m d l).A)) =
          ∑ d, log (Fintype.card (Residue (m d l).toMultiplier))) ∧
      ∀ (a : Fin G) (j : Fin (G^2)) (t : Fin (lengthOf B) → ℝ),
        Closing G (top k (log G)) p (translated B s a j t (index B s none)) →
        ∀ d, Unit1855 G (top k (log G)) m d (prime B s p q d) (translated B s a j t d) := by
  have : Fact p.Prime := ⟨hp⟩
  choose runs prod norm useRun using fun b => block1852 B s b (near b)
  let c := fun _ : L => ordinary1818 (Erdos366.RunFactors.rational E p hp.pos)
  have last (l : L) : ((c l).value : E) = (p:E) := by
    change ((p : 𝓞 E) : E) = _
    rw [RingOfIntegers.coe_eq_algebraMap,map_natCast]
  let m := insert1854 B s c runs
  refine ⟨m,product1854 B s c runs p q last prod,?_,?_⟩
  · have hg : G ≠ 0 := by
      intro hz
      rw [hz,Nat.cast_zero,log_zero] at hl
      exact not_le.mpr zero_lt_one hl
    let a : Fin G := ⟨0,Nat.pos_of_ne_zero hg⟩
    let j : Fin (G^2) := ⟨0,pow_pos (Nat.pos_of_ne_zero hg) _⟩
    refine total1870 B s c runs (fun _ => rfl) ?_
    exact fun b => block1869 B s b (q b) (runs b) (prod b) a j 0 (useRun b a j 0)
  intro a j t finish d
  rcases either1851 B s d with rfl | ⟨b,i,rfl⟩
  · rw [prime_last]
    obtain ⟨_,sp,⟨v⟩,hv,full,tiles⟩ := finish
    have slot := Erdos366.RunFactors.finish_slot v sp full tiles hv
    have eq : m (index B s none) = c := last1854 _ _ _ _
    refine ⟨ending1853 _ _ eq slot,hv,?_⟩
    rw [eq]
    exact slot.2.2.1
  · have eq : prime B s p q (slot1851 B s b i) = q b := prime_one _ _ _ _ _
    rw [eq]
    have hbound : log (q b) ≤ top k (log G) :=
      (le_add_of_nonneg_right (Erdos366.RunFactors.budget_nonneg E)).trans
        (prime_size B s b hl big (near b).2.2.2)
    refine ⟨splice1853 B s b m (runs b) (some1854 B s c runs b) i _ _ (useRun b a j t i),
      hbound,?_⟩
    intro l σ
    unfold m
    rw [some1854]
    exact (norm b i l σ).trans (exp_le_exp.mpr hbound)


variable (P₀ : Supply1856 B) (t : Fin (lengthOf B) → ℝ)

theorem shared1870 {x : Fin (lengthOf B) → Fin (k+1) → ℝ}
    (pl : Erdos366.GroupOrder.Placed G B.J B.P B.R e x t)
    (hl : 1 ≤ log G) (big : B.C + 2 + Erdos366.RunFactors.budget E ≤ (log G)^8) :
    ∃ m, Rates1856 B P₀ t m ∧ (∀ a b s, m a s = m b s) ∧
      ∀ a s l, (∑ d, log (Fintype.card (m a s d l).A)) =
        ∑ d, log (Fintype.card (Residue (m a s d l).toMultiplier)) := by
  choose M pro bal good using fun s => level1870 B s (P₀.p s) (P₀.q s)
    (P₀.hp s) (P₀.near s) hl big
  refine ⟨fun _ s => M s,?_,(fun _ _ _ => rfl),fun _ s => bal s⟩
  intro a s
  refine ⟨?_,pro s⟩
  intro j d
  have last := indexed_closing B s a j t (P₀.p s) (P₀.q s) pl
    (P₀.eqn s) (P₀.hp s) (P₀.sp s) (P₀.place s)
  rw [prime_last] at last
  exact good s a j t last d

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.total1870
#print axioms Erdos366.Skeleton.Neutral.level1870
#print axioms Erdos366.Skeleton.Neutral.shared1870
