import SK1514Sizes
import DE12Path
import SK1520Numeric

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


open Erdos366.SingleRuns Erdos366.Paths Erdos366.LinearGate
open Erdos366.QuotientTerm Erdos366.DigitLifts Module
set_option maxRecDepth 15000

omit [IsGalois ℚ E] in
theorem thresholds1520 (C C₀ cap : ℝ) (k e D : ℕ) (hc : 1 ≤ C) :
    ∀ᶠ G : ℕ in atTop,
    ∀ (B : Board L E G k e) (t : Fin (lengthOf B) → ℝ)
      (tag : L → Sector) (tree : Tree L Unit)
      {x₁ : Fin (lengthOf B) → Fin (k+1) → ℝ},
    Erdos366.GroupOrder.Placed G B.J B.P B.R e x₁ t →
    Caps B C → B.C ≤ C₀ → (∀ l, (tag l).mass ≤ (rootSector tree).mass * C) →
    Erdos366.ShadowGate.Ready D (finrank ℚ E) G 2 ∧
    (G:ℝ)^6 + (G:ℝ)*cap ≤ testTop G ∧
    Conditions B t C (envelope1514 G) 9 tag tree (share d) ∧
    B.C + 2 + Erdos366.RunFactors.budget E ≤ (Real.log G)^8 ∧
    heightAt (envelope1514 G) (G * stride B) ≤ C*(G:ℝ)^103 ∧ stride B ≤ G^1 := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [Erdos366.ShadowGate.ready_eventually D (finrank ℚ E) 2,
    eventual_room C₀ E,shares1520 d,Erdos366.UniformStep.log_large ((k:ℝ)+3),
    ht.eventually (eventually_ge_atTop 20),ht.eventually (eventually_ge_atTop cap),
    ht.eventually (eventually_ge_atTop C),ht.eventually (eventually_ge_atTop (Real.log (fieldCost E)))]
    with G ready room small logBound hg hp hC hF
  intro B t tag tree x₁ pl hcap hB hm
  have two : 2 ≤ (G:ℝ) := (by norm_num : (2:ℝ) ≤ 20).trans hg
  have one := one_le_two.trans two
  have pos : 0 < G := Nat.cast_pos.mp (zero_lt_one.trans_le one)
  have step : stride B ≤ G := Nat.cast_le.mp ((stride1520 B pos hcap).trans hC)
  have big : B.C + 2 + Erdos366.RunFactors.budget E ≤ (Real.log G)^8 :=
    (add_le_add (add_le_add hB le_rfl) le_rfl).trans room.2
  have size : (G:ℝ) ≤ envelope1514 G := by
    unfold envelope1514
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 5))
    simpa only [pow_one] using (pow_le_pow_right₀ one (by decide : 1 ≤ 100))
  have bound : Erdos366.GroupOrder.top k (Real.log G) ≤ envelope1514 G :=
    B.good.2.1.trans ((half_le_self (Nat.cast_nonneg G)).trans size)
  refine ⟨ready,cutoff1520 two hp,?_,big,height1520 hg hc step,by simpa only [pow_one] using step⟩
  exact ⟨two,ready.1,hc,hcap,fun l => by unfold share; positivity,small,hm,one.trans size,
    hF.trans size,bound,logBound1520 hc logBound,⟨x₁,pl.2.1⟩⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.thresholds1520
