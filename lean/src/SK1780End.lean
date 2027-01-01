import SK1770End
import SK1774End
import SK1777End
import SK1778End
import SK1779End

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


open Global366.GainLink.Packet
open Erdos366.QuotientTerm Erdos366.MarkerGate Erdos366.RingGate Erdos366.Product
open Erdos366.BaseChange Erdos366.RawPacket Erdos366.SourceCost
open Erdos366.PacketFamily Erdos366.ShadowField Erdos366.MarkerFee
open WindowPrice
open OAI.NumberTheory.Beal.Cone.Body
open scoped NumberField BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 17500
variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
    (b : Cell1504 G δ tag I t)
omit [IsGalois ℚ E]

def access1780 (U : Test E b.B) : Prop :=
  ∀ {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
    {s T : ℝ}, 0 ≤ s → 0 ≤ T → T ≤ s * (G:ℝ)^300 →
    ∀ (Ω : World Z.series) (w : Ω.Val (fun _ => b.Y)),
    Ω.Sees ((U.scale s).read Z) w →
    let z : Ω.Val (fun _ => Extension (batch G) δ) := fun i u => b.out (w i u)
    let X := fun l i u => b.leaf.f (b.back (w i u)) l
    Ω.Typed (rootSector t) z ∧ Erdos366.ImageGate.Through Ω I t
      (fun l => letter δ (b.leaf.M l) Ω (X l)) z T

def charged1780 (U : Test E b.B) (amount : ℝ) : Prop :=
  ∀ {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {g : Y → b.Y}
    (loc : B.Local b.B g) {v : FinPlace E} {κ : ℝ} {Q : TestPrice E}, Q.At v κ →
    ∀ T : Test E B, (∀ Z : ScaledModel v κ, (((piece1505 b).taps.pull loc).read Z) ≤ T.read Z) →
    Q.cost (T + U.pull loc) ≤ Q.cost T + amount

theorem repair1780 (built : built1778 b.leaf δ I t b.B b.back b.body b.out)
    (ord : Ordered I t) (hg : 1 ≤ Real.log G) (ε : ℝ) (he : 0 < ε) :
    let e := phase1503 E t G
    ∃ U : Test E b.B, U.Taps ∧ access1780 b U ∧
      charged1780 b U (e+e+((Module.finrank ℚ E:ℝ)*e+ε)) := by
  intro e
  let F := Erdos366.ShadowProduct.table (batch_positive G) δ (frame E)
  obtain ⟨p,v,a,r,layout,inp,back,body,out⟩ := built
  obtain ⟨U,tu,get⟩ := (tree1777 E layout ord inp).2 ε he
  refine ⟨U,tu,?_,?_⟩
  · intro v₀ κ Z s T hs hT lim Ω w hw z X
    have seen : Ω.Sees (p.read Z.series s) w := hw.mono ((get v₀ κ Z).2 s hs)
    have hb : T * 3^depth t ≤ 3*(s*Erdos366.ShadowGate.cap t G) := by
      unfold Erdos366.ShadowGate.cap Erdos366.ShadowGate.marker
      calc
        _ ≤ (s * (G:ℝ)^300) * 3^depth t := mul_le_mul_of_nonneg_right lim (by positivity)
        _ = s * (3^depth t * (G:ℝ)^300) := by ring
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
    have hH : 0 ≤ Erdos366.ShadowGate.cap t G := by
      unfold Erdos366.ShadowGate.cap Erdos366.ShadowGate.marker
      positivity
    have ans := through1770 Z F layout (one_le_pow₀ hg) hH ord inp hs hT hb seen
    have hz : z = fun i u => F (v (w i u)) := by unfold z; rw [out]
    have hx : (fun l => letter δ (b.leaf.M l) Ω (X l)) =
        fun l i u => F (leaf_map b.leaf l (p.back (w i u))) := by
      funext l i u
      unfold letter X
      rw [back]
      exact (Erdos366.ImageGate.matrix_read (δ:=δ) (M:=b.leaf.M)
        (batch_positive G) (b.leaf.f (p.back (w i u))) l).symm
    rw [hz,hx]
    exact ans
  · intro Y _ _ B g loc v₀ κ Q hQ T ht
    refine price1779 hQ (pieceCode1505 b) loc ?_ T ht
    intro Z
    refine ⟨p.read Z.series 1,?_,(get v₀ κ Z).1⟩
    rw [body]
    exact realizes1774 Z layout

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.access1780
#print axioms Erdos366.Skeleton.Neutral.charged1780
#print axioms Erdos366.Skeleton.Neutral.repair1780
