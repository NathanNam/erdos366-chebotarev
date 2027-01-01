import SK1524Bands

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
open Erdos366.UniformStep (grain pad log_large)
open Erdos366.Skeleton.Prime
open Real
set_option maxHeartbeats 3900000

theorem supply1524 (intervals : PrincipalIntervals) : BoardSupply := by
  intro F inst nf gal hi M hm p₀ aux k e he C₀ hc
  have e₁ : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have hp : (0:ℝ) < 2*e := by linarith
  have ab : 1/(2*e:ℝ) ≤ k+3 := by
    have le : 1/(2*e:ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have big := (tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [intervals F hi M hm p₀ aux _ _ (one_div_pos.mpr hp) ab,
    big.eventually (eventually_ge_atTop (2*(3+C₀))), eventually_ge_atTop 1]
    with G h large hg
  change 2*(3+C₀) ≤ (log G)^8 at large
  intro m _ _ grid
  have hl : 1 ≤ (log G)^8 := by linarith
  have bands := fun i => h _ (gridBand1524 he hg hl m grid i)
  choose p pp using bands
  refine ⟨p,fun i => ⟨pp i,(supplyPlace1524 (pp i)).1⟩,?_⟩
  intro β ft B cap eqn
  have runs (s : Fin (k+1)) (b : Block B s) :=
    h _ (.inl (runBand1524 B cap large s b))
  choose q hq using runs
  have near (s : Fin (k+1)) (b : Block B s) : Near B s b (q s b) := by
    have r := hq s b
    obtain ⟨⟨v⟩,principal⟩ := supplyPlace1524 r
    exact ⟨r.1,r.2.2.2.1,⟨v,principal v _⟩,r.2.2.2.2.2⟩
  exact ⟨⟨fun s => p (some s),q,fun s => eqn (some s),fun s => (pp (some s)).1,
    fun s => (pp (some s)).2.2.2.1,fun s => (supplyPlace1524 (pp (some s))).1,near⟩,
    fun _ => rfl,fun s b => ⟨(hq s b).2.1,(hq s b).2.2.1⟩⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supply1524
