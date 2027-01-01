import SK1829End
import CR11Approx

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


omit [IsGalois ℚ E]
open Erdos366.FixedTaps
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw ProbeRequest)
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BillIdentity WindowPrice
open Erdos366.DigitPrice Erdos366.BillGate Erdos366.BatchGate
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {D : Env Y} {β K : Type} [Fintype β] [Fintype K]

theorem approx_cold1831 (S : WindowPrice.System E)
    {tag : β → Sector} {R₀ : K → List (Entry β E)} {R : List (Entry β E)}
    {c : β → ℝ} {G n : ℕ} {M ε C B η ω ρ : ℝ}
    {b o : Test E A} {b' o' : Test E D} {l : List (Mark E A)} {l' : List (Mark E D)}
    (hκ : 0 < κ) (hb : b.Taps) (ho : o.Taps) (hb' : b'.Taps) (ho' : o'.Taps)
    (he : 0 ≤ ε) (hn : 0 ≤ η) (hw : 0 < ω) (hB : 0 ≤ B)
    (pos : 0 < (Fintype.card K:ℝ) * batch G * ω)
    (pairs : ∀ L : ScaledModel v κ, ∃ a a' H,
      Paired1829 tag R₀ R c G n M κ ε C B η ω a a' H ∧
      labBill L b o l - labBill L b' o' l' ≤
        a - a' + ((Fintype.card K:ℝ) * batch G * ω) * ρ) :
    netCost S.C b (o + tests l) (∑ i, capacity (batch G) tag ε (R₀ i))
      ((Fintype.card K:ℝ) * batch G * ω) ≤
    netCost S.C b' (o' + tests l') (∑ i, capacity (batch G) tag ε (R₀ i ++ R))
      ((Fintype.card K:ℝ) * batch G * ω) + (Erdos366.ReturnGate.loss G n C B η ε + ρ) +
    κ * ((o + tests l).fee / v.place.weight) / ((Fintype.card K:ℝ) * batch G * ω) := by
  apply cold_transfer S hκ hb hb'
    ((Test.all_add _ _ _).mpr ⟨ho.pure, tests_pure l⟩)
    ((Test.all_add _ _ _).mpr ⟨ho'.pure, tests_pure l'⟩) pos
  intro L
  obtain ⟨a,a',H,h,cmp⟩ := pairs L
  have w := (pointwise1829 h he hn hw hB pos).2.2.2
  rw [lab_identity,lab_identity] at cmp
  exact one_sided pos w cmp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.approx_cold1831
