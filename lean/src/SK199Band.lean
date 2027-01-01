import SK199Boxes
import SK199ArchSize
import SK199Away
import SK199UltraPole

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


open Global366.SymStep Erdos366.Skeleton.ShortRows
open Erdos366.DMap Global366.GainLink.Packet Global366.GainLink
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
/-- There is a common threshold for all places, for all choices
of pair and scalar and for every column. -/
theorem localLift199 (hn : 0 < n) (hT : Wdata x y T) {ρ : ℝ} (hρ : 1 < ρ)
    (η ε : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ (z : E) (U : Quad E),
      offsetScalar199 D n (ρ^j) ρ η z → shortPair199 d T D σ (ρ^j) ρ ε U →
      ∀ (i : Fin (n+1)) (p : Nat.Primes) (v : PPlace E p.val),
        localRows d T D none σ (ρ^j) ρ p v (lift199 n z U i) := by
  filter_upwards [bandWeight183 D hT hρ,awayNorm199 d D hρ] with j hweight hsafe
  intro z U hz hU i p v
  obtain ⟨hz₀,hz₁⟩ := hz.2.1 p v
  obtain ⟨hflag,hpole,hoff⟩ := hU.2.1 p v
  have hw := weightDetect199 (S := S) T hn p v
  dsimp only [localRows]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨l,hl⟩
    have hne : (T p v).w ≠ 0 := fun he => hl (hw.mpr he l)
    have hnr : ¬∃ m, ShortRows.resonant D (ρ^j) ρ p m := fun hm => hne (hweight p hm v)
    obtain ⟨V,he,hb⟩ := hflag hne
    exact flagLift199 (S := S) T p v σ i (pow_nonneg (zero_le_one.trans hρ.le) _)
      z U (hz₀ hnr) V he hb
  · intro m hm
    obtain ⟨V,hV,hB⟩ := hpole m hm
    have hu := (bandPos183 D hm.1.le).trans (bandMid183 D hm.1).1
    exact lambdaLift199 d p v σ ((frob v.val)⁻¹ * σ) z U hu (hsafe p v m hm)
      (hz₁ m hm) V hV hB i
  intro hzero hnr l
  obtain ⟨ha,hb,hc,hd⟩ := hoff (hw.mp hzero) hnr
  exact ultraIntegral199 v.val i l (hz₀ hnr) ha hb hc hd

/-- The complete high-degree basis, including the actual flag test
and the completion-valued error test for every resonant cell. -/
theorem liftBand199 (hn : 0 < n) (he : Even n) (hT : Wdata x y T) {ρ η ε : ℝ}
    (hρ : 1 < ρ) (hη : 0 < η) (hε : 0 < ε) (heps : (n:ℝ)*ε < η/2) :
    ∀ᶠ j : ℕ in atTop, ∀ (z : E) (U : Quad E),
      offsetScalar199 D n (ρ^j) ρ η z → shortPair199 d T D σ (ρ^j) ρ ε U →
        atBand d T D none σ η ρ j := by
  have hl := (tendsto_pow_atTop_atTop_of_one_lt hρ).eventually
    (eventually_ge_atTop ((n:ℝ)*Real.log 2 / (η/4)))
  filter_upwards [hl,localLift199 d T D σ hn hT hρ η ε] with j hlog hj
  intro z U hz hU
  refine ⟨liftBasis199 n hz.1 hU.1,fun i => ?_⟩
  have hi : liftBasis199 n hz.1 hU.1 i = lift199 n z U i := liftBasisValue199 _ _ i
  erw [hi]
  refine ⟨hj z U hz hU i, fun τ l => ?_⟩
  obtain ⟨ha,hb,hc,hd⟩ := hU.2.2 τ
  exact sizeArch199 d hn he τ i l (pow_pos (one_pos.trans hρ) _) hε heps
    ((div_le_iff₀ (by positivity : 0 < η/4)).mp hlog) (hz.2.2 τ) ha hb hc hd

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.localLift199
#print axioms Erdos366.Skeleton.Neutral.liftBand199
