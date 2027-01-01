import SK1523Signed
import BN78Finish
import BO78Finish
import BX78Price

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


open Erdos366.SiteGate Erdos366.FreshGate Erdos366.JointGate Erdos366.AgreeGate
open Erdos366.RingGate Erdos366.AlignGate

omit [IsGalois ℚ E] in
theorem uniformRing1523 (sys : WindowPrice.System E) (σ : Shape) (R : ℝ) :
    ∀ᶠ g : ℕ in atTop, UniformRing sys σ R g := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_small (levels σ)),
    tendsto_natCast_atTop_atTop.eventually (eventual_budget (levels σ) R)] with g hp small
  intro v Z same
  let J := strip 0 ((offset g)^2/2) (by unfold offset; positivity)
  obtain ⟨lists,sg⟩ := signed1523 sys σ hp Z same
  have cmp : Erdos366.AgreeGate.Comparison Z.series σ g R J := by
    intro V _ F _ _ n hn B hb top lim β _ tag d s a R₀ A h hh
    have tiny := small B hb lim
    have hc := Z.tendsto_b.comp Z.tendsto_fst
    constructor
    · intro q
      rw [← cutoff_eq _ hb]
      exact tail_prices Z.series hc a hp.1 hp.2 rfl hn hb top tiny hh A q
    · intro b e w c bp cp eq len
      have div (v : V) : 2 ^ levels σ ∣ n v := by
        obtain ⟨l,z,_⟩ := a.2.2.2 v
        rw [← z,shape_depth]
        exact halves (Erdos366.SiteGate.plan l)
      exact return_price lists sg hc a hp.1 hp.2 rfl hn hb top tiny hh A
        (Erdos366.JointGate.full n) (by simp [Erdos366.JointGate.full]) div bp cp eq len
  intro O V _ _ b A m hm B hb top lim β _ tag d s q M L a h hh
  exact Erdos366.RingGate.matrix_price cmp hm hb top lim q a hh

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.uniformRing1523
