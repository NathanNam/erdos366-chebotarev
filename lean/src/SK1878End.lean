import SK1877End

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
open Erdos366.UniformStep (grain log_large)
open Real
open scoped NumberField
set_option maxHeartbeats 2600000

theorem windows1878 (h : Spectral96) : SplitIntervals1876 := by
  intro F _ _ _ hi P _ p₀ aux a b ha _
  let _ : IsTotallyComplex F := ⟨fun v => ⟨v.embedding, hi v.embedding, v.mk_embedding⟩⟩
  have hd : 1 < Module.finrank ℚ F := by
    have hp := Module.finrank_pos (R := ℚ) (M := F)
    have he := IsTotallyComplex.finrank F
    omega
  obtain ⟨c,C,B,hc,hC,_,est⟩ := h F hi hd
  have bound := est {(1 : Gal(F/ℚ))} (Or.inr (Finset.card_singleton _))
  have hp : 0 < (Module.finrank ℚ F:ℝ) := by exact_mod_cast Module.finrank_pos
  have room := margin1805 a c ((1+exp 1)*C) _ ha hc (by positivity) (inv_pos.mpr hp)
  filter_upwards [avoid1807 aux a ha,room,scales1805 a c (log 2) ha hc,log_large 0]
    with G avoid big low hg
  intro u hu
  have hu' := hu.imp (fun x => x.1) (fun x => x.1)
  have pos : 0 ≤ grain G := (exp_pos _).le
  have small : grain G ≤ 1 := by
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg hg _))
  have rise := rise1877 hc hC bound (low u hu').1.le pos small (big u hu')
  obtain ⟨p,prime,split,lo,up⟩ := hit1877 (exp_pos u).le
    (exp_le_exp.mpr (le_add_of_nonneg_right pos)) rise
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr prime.pos
  have left := ((lt_log_iff_exp_lt pp).mpr lo).le
  obtain ⟨out,ne⟩ := avoid u hu' p left
  exact ⟨p,prime,out,ne,split,left,(log_le_iff_le_exp pp).mpr up⟩

theorem count1878 (h : OldClassCount) : SplitIntervals1876 := by
  exact windows1878 (spectral96_iff_old_count.mpr h)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.windows1878
#print axioms Erdos366.Skeleton.Neutral.count1878
