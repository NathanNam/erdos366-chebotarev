import SK222Moving
import SK222ExitScalar
import SK222Tighten
import SK222Exit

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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
/-- One scalar works for every row in the smaller ball. Each of its
two factors is integral at all finite places and costs at most sε/4. -/
theorem carry222 (hT : Wdata x y T) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ᶠ j : ℕ in atTop,
      let ρ := Real.exp δ
      ∃ c : E, c ≠ 0 ∧
        ∀ z ∈ rowBall183 (boxes221 d T D σ (ρ^j) ρ) (ρ^j * (-(2:ℝ)/3 - ε/2)),
          c • z ∈ rowBall183 (boxes221 d T D σ (ρ^(j+1)) ρ) (ρ^(j+1) * (-(2:ℝ)/3 + ε)) := by
  have hq : 0 < ε/4 := by positivity
  obtain ⟨a,ha,hA⟩ := tighten222 T σ hT hq
  obtain ⟨b,hb,hB⟩ := exit222 D hq
  obtain ⟨f,hf,hF⟩ := scaleMargin222 hε
  refine ⟨min a (min b f),lt_min ha (lt_min hb hf),fun δ hδ => ?_⟩
  obtain ⟨hd,hu⟩ := hδ
  obtain ⟨ha',hbf'⟩ := lt_min_iff.mp hu
  obtain ⟨hb',hf'⟩ := lt_min_iff.mp hbf'
  have hρ := Real.one_lt_exp_iff.mpr hd
  filter_upwards [hA δ ⟨hd,ha'⟩,hB δ ⟨hd,hb'⟩,moving222 d T D σ hρ] with j hh hsum hmove
  have hs := pow_pos (Real.exp_pos δ) j
  obtain ⟨u,hu₀,huf,hui,hflags⟩ := hh
  obtain ⟨w,hw₀,hwf,hwi,hexit⟩ := clearing222 (E := E) D hs hρ (ε := ε/4) hsum
  refine ⟨u*w,mul_ne_zero hu₀ hw₀,carry183 (fun z hz v => ?_) (fun v => ?_)⟩
  · let p := v.resPrime
    let q : PPlace E p.val := ⟨v,rfl⟩
    have hz' : (atPlace221 d T D σ ((Real.exp δ)^j) (Real.exp δ) p q).Contains v z :=
      hz v
    change (atPlace221 d T D σ ((Real.exp δ)^(j+1)) (Real.exp δ) p q).Contains v _
    by_cases hzero : (T p q).w = 0
    · rw [mul_smul]
      refine sameBox222 v _ u (huf v) _ (hmove p q hzero w (hwf v) ?_ z hz')
      intro m hm hn
      rw [pow_succ'] at hn
      exact hexit p q m hm hn
    rw [atPlace221,ite_eq_left hzero] at hz'
    rw [atPlace221,ite_eq_left hzero,pow_succ',mul_comm u w,mul_smul]
    exact sameBox222 v _ w (hwf v) _ (hflags p q _ hz')
  · rw [map_mul]
    refine (mul_le_mul (hui v) (hwi v) ((Place.inf v).abv.nonneg w) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp,pow_succ']
    linarith only [hF δ ⟨hd,hf'⟩ _ hs]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.carry222
