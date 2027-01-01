import SK1492Column
import SK196End
import SK175Selected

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


open scoped BigOperators
open Finset WindowPrice Profile Gauss ScaledModel Erdos366.Chain Erdos366.Register Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 5400000
set_option maxRecDepth 32000
variable {K X : Type} [Field K] [NumberField K] {A : Env X}

open Erdos366.PacketCosts
def rev1492 (g : Factor) : Factor := ⟨g.val⁻¹, inv_pos.mpr g.property⟩
def reversed1492 := dilation.map rev1492
def rescale1492 (g : Factor) : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => ((match ch.1 with
    | .tap a => Cmd.tap a
    | .win w B => Cmd.win w (B.scale (rev1492 g).val (rev1492 g).property)), g.val * ch.2)

variable [Finite X] [Nonempty X]
structure Sheet1492 (K : Type) [Field K] [NumberField K] where
  T : Test1162 K
  F : Family1475 T
  taps : List (Exact1162 T)

def Sheet1492.models (b : Sheet1492 K) (t : Test K A) : Prop :=
  ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws] (g : Factor),
    reported1162 L b.T b.taps 0 0 (rev1492 g) =
      (rev1492 g).val * L.testPrice.cost (rescale1492 g t)

def Sheet1492.admissible (b : Sheet1492 K) (V : Finset (FinPlace K)) : Prop :=
  (∃ R : Set ℝ, R.Countable ∧ Dense R ∧ allowed1162 R b.T ∧
    ∀ t ∈ b.taps, directions1162 R t.c.I ∧ directions1162 R t.c.J) ∧
  ∀ i x w, 1 < (w : FinPlace K).abv (arg1162 b.T i x) → w ∈ V

def below1492 (b b' : Sheet1492 K) (κ : ℝ) : Prop :=
  ∀ (v : FinPlace K) (L : ScaledModel v 0) [L.WindowLaws] (w : InfinitePlace K) (g : Factor),
    reported1162 L b.T b.taps 0 (shift1476 b.F κ w) (rev1492 g) ≤
      reported1162 L b'.T b'.taps 0 0 (rev1492 g)

def extraBill1492 (b : Sheet1492 K) (κ : ℝ) :=
  ∑ w : InfinitePlace K, (Place.inf w).weight * extra1476 b.F κ w

variable (p : Plan d G)

def entries1492 (b : Sheet1492 E) (C : ℝ) : Prop :=
  aggregate1478 b.F p.κ₀ explicit1486 = (∑ a, ∑ i, ∑ l, currentCharge d p a i l) ∧
  extraBill1492 b p.κ₀ =
    (∑ a, ∑ c : Current d, ∑ m, ∑ z ∈ p.old a, oldCharge d p a c m z) + C

def stepOne1492 : Prop :=
  ∀ B : Test E (Calibration.first d p).env, B.Taps →
  ∀ (J : Type) [Fintype J] (W : J → Win E (Calibration.first d p).env) (I : J → Band) (H V : J → ℝ),
    (∀ j, (W j).tau = 0) →
    (∀ j (φ : E →+* ℂ) x, ‖φ (arg1492 (W j) x)‖ ≤ Real.exp (V j)) →
    let T := B + (Calibration.first d p).markers + ∑ j, Test.win (W j) (I j) (H j)
    let T' := B + (Calibration.first d p).markers + ∑ j, Test.win (W j) (I j)
      (H j + max (p.κ₀ * V j / (I j).lo) (p.κ₀ * V j / (I j).hi))
    ∀ F : Finset (FinPlace E), T.Covered F →
      ∃ b b' : Sheet1492 E, b.models T ∧ b'.models T' ∧ b.admissible F ∧
        below1492 b b' p.κ₀ ∧
        entries1492 d p b (∑ j, p.κ₀ * (W j).cut.I.mass * Real.log 5 / (I j).lo)

variable (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K)))
    (v₀ : FinPlace K) (sys : WindowPrice.System K)

def stepTwo1492 : Prop :=
  ∀ {Y : Type} [Finite Y] [Nonempty Y] {A₀ : Env Y}
    (t : Test K A₀) (b : Sheet1492 K), b.models t →
    sys.C.cost t = reversed1492 (reported1162 (Z₀.coldLab v₀) b.T b.taps 0 0) ∧
    ∀ (v : FinPlace K) (κ : ℝ) (hk : 0 < κ),
      (sys.W v κ).cost t = reversed1492 (fun g => Z₀.mean v κ fun z =>
        reported1162 (Z₀.thermalLab hk z) b.T b.taps 0 0 g)

def stepThree1492 : Prop :=
  ∀ (b : Sheet1492 E) (C : ℝ), entries1492 d p b C →
    aggregate1478 b.F p.κ₀ explicit1486 ≤ normalizer (Calibration.first d p) * archFee d p + C ∧
    aggregate1478 b.F p.κ₀ explicit1486 + extraBill1492 b p.κ₀ =
      normalizer (Calibration.first d p) * archFee d p + C

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rev1492
#print axioms Erdos366.Skeleton.Neutral.reversed1492
#print axioms Erdos366.Skeleton.Neutral.rescale1492
#print axioms Erdos366.Skeleton.Neutral.Sheet1492
#print axioms Erdos366.Skeleton.Neutral.Sheet1492
#print axioms Erdos366.Skeleton.Neutral.Sheet1492
#print axioms Erdos366.Skeleton.Neutral.below1492
#print axioms Erdos366.Skeleton.Neutral.extraBill1492
#print axioms Erdos366.Skeleton.Neutral.entries1492
#print axioms Erdos366.Skeleton.Neutral.stepOne1492
#print axioms Erdos366.Skeleton.Neutral.stepTwo1492
#print axioms Erdos366.Skeleton.Neutral.stepThree1492
