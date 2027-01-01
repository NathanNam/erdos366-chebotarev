import SK1780End
import SK1787End
import SK1598Tap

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


open WindowPrice Erdos366.QuotientTerm
open scoped NumberField
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
variable {δ : 𝓞 E} {I out : Sector} {t : Tree L Unit} {tag : L → Sector}
    (z : Piece E L G out tag)
omit [IsGalois ℚ E]

def paid1799 (U : Test E z.env) (e : ℝ) : Prop :=
  ∀ {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {g : Y → z.Ω}
    (loc : B.Local z.env g) {v : FinPlace E} {κ : ℝ} {Q : TestPrice E}, Q.At v κ →
    ∀ T : Test E B, (∀ Z : ScaledModel v κ, ((z.taps.pull loc).read Z) ≤ T.read Z) →
      Q.cost (T + U.pull loc) ≤ Q.cost T + e

def coupled1799 (b : Cell1504 G δ tag I t) (U : Test E z.env) : Prop :=
  ∃ f : z.Ω → b.Y, z.env.Local b.B f ∧
    (∀ w l j, z.leaf l j w = (b.leaf.f (b.back (f w)) l).val j) ∧
    (∀ w j, z.value j w = coeff1501 δ j (b.out (f w))) ∧
    ∃ V : Test E b.B, access1780 b V ∧
      ∀ {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
        (s : ℝ) (W : World Z.series) (y : W.Val (fun _ => z.Ω)),
        W.Sees ((U.scale s).read Z) y →
        W.Sees ((V.scale s).read Z) (fun j u => f (y j u))

omit [Fintype L] in
theorem vacant1799 {e : ℝ} (he : 0 ≤ e) : paid1799 z 0 e := by
  intro Y _ _ B g loc v κ Q _ T _
  rw [map_zero,add_zero]
  exact le_add_of_nonneg_right he

theorem cell1799 (b : Cell1504 G δ tag I t)
    (built : built1778 b.leaf δ I t b.B b.back b.body b.out)
    (ord : Ordered I t) (hg : 1 ≤ Real.log G) :
    let w := sharpPiece1598 (piece1505 b)
    ∃ U : Test E w.env, U.Taps ∧ paid1799 w U (amount1787 E t G) ∧ coupled1799 w b U := by
  intro w
  obtain ⟨U,tu,access,cost⟩ := repair1780 b built ord hg _ (pos1787 t G)
  refine ⟨U,tu,?_,id,(fun _ _ _ h => h),(fun _ _ _ => rfl),(fun _ _ => rfl),
    U,access,(fun _ _ _ _ h => h)⟩
  intro Y _ _ B g loc v κ Q hQ T h
  apply cost loc hQ T
  intro Z
  have hh := h Z
  change (((piece1505 b).taps + Test.tap (coding1598 (piece1505 b)) 0).pull loc).read Z ≤
      T.read Z at hh
  have eq := map_add (Test.pull (show B.Local (piece1505 b).env g from loc))
    (piece1505 b).taps (Test.tap (coding1598 (piece1505 b)) 0)
  erw [eq,Test.read_add] at hh
  exact le_trans le_sup_left hh

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.paid1799
#print axioms Erdos366.Skeleton.Neutral.coupled1799
#print axioms Erdos366.Skeleton.Neutral.vacant1799
#print axioms Erdos366.Skeleton.Neutral.cell1799
