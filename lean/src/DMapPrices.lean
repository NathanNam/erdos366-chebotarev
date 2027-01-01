import DMapGraph
import DMapRows

/-! End-use inequalities only. Readings abbreviates actual common source
evaluations AFTER the required averages. This is not a model of §7.
Existence of arbitrary Readings would not establish calibration. -/
namespace Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000
variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

/-- Fixed G and fixed tests. Both mixed entries, baseSmall, warmSmall,
reserve and pivots include the same weighted S₀ sum. baseSmall is C(T⁰)
times the mass of S₀. oldLoss is the analogous sum of differences
over S₁. pure averages C(T⁻) - C(T⁰) without a place sum. -/
structure Readings (L : Type) where
  baseSmall : ℝ
  warmSmall : ℝ
  reserve : ℝ
  mixedZero : ℝ
  mixedWarm : ℝ
  pivots : ℝ
  oldLoss : ℝ
  pure : ℝ
  fee : ℝ
  width : ℝ
  logPrefix : ℝ
  oldLogs : L → ℝ

variable (d : Presentation x y P S L n)
  (Y : System F (Module.finrank ℚ F) n) (W : Family F) (g : Padding d)
  (r : Readings L)

def massSum : ℝ := ∑ i, R (counts d.marked i)
def leafContacts : ℝ :=
  ∑ i, ∑ l, d.mesh.C (indicator d.marked i l) / ((2:ℝ)^d.depth l)⁻¹
def oldPrice : ℝ :=
  ∑ i, ∑ l, R (indicator d.marked i l) * r.oldLogs l /
    ((Module.finrank ℚ F : ℝ) * ((2:ℝ)^d.depth l)⁻¹)

/-- §8.3, eq:D-PF. -/
def Neutral (b : ℝ) : Prop :=
  r.baseSmall - r.warmSmall + r.oldLoss ≤ r.pure + r.fee + b

/-- §8.4, eq:Dprice. -/
def PureCeiling (b : ℝ) : Prop :=
  r.pure ≤ -(r.width - r.logPrefix) * massSum d + graphMain d g + b

/-- §8.4, eq:Dfee. -/
def MarkerCeiling (b : ℝ) : Prop :=
  r.fee ≤ r.width * massSum d + leafEnergy d + leafContacts d + oldPrice d r + b

/-- §8.5, eq:D5reduced. Only the two indicated test families. -/
def Reduced (cold warm individual reducedWarm s G : ℝ) : Prop :=
  individual - reducedWarm - s * G^110 ≤ cold - warm

/-- §8.5, eq:D5old. -/
def OldFloor (b : ℝ) : Prop := oldPrice d r ≤ r.oldLoss + b

/-- §8.5, eq:D5prior. -/
def PriorFloor (b : ℝ) : Prop :=
  leafContacts d + r.logPrefix * massSum d ≤ r.mixedZero - r.mixedWarm + b

/-- §8.5, eq:D5exchange after the finite product formula. -/
def ExchangeFloor (b : ℝ) : Prop :=
  r.pivots + (∑' p, d.lengthPrime Y p) - scaledDet d g - packetContact d ≤
    r.mixedWarm - r.warmSmall - r.reserve + b

/-- §8.5, eq:D5cold. This bracket is SUBTRACTED. -/
def ColdCeiling (b : ℝ) : Prop :=
  r.mixedZero - r.baseSmall - r.reserve ≤
    Module.finrank ℚ F * (∑' p, graphFlags d W g p) + r.pivots + b

/-- Price cuts for the same r, with total unnormalized loss. Only the
sum must fit. This is a ledger, not a construction of the readings. -/
def CostCuts (η : ℝ) : Prop :=
  ∃ a b c k l m h : ℝ,
    Neutral r a ∧ PureCeiling d g r b ∧ MarkerCeiling d r c ∧
    OldFloor d r k ∧ PriorFloor d r l ∧ ExchangeFloor d Y g r m ∧
    ColdCeiling d W g r h ∧ a+b+c+k+l+m+h ≤ η * (Module.finrank ℚ F * Orders.J n)

/-- Two concrete intermediate targets when following the rows argument. -/
def Bands : Prop := ∃ D : Mesh, RowMesh d D ∧ SelectedRows d W D
def Counts : Prop := ∃ D : Mesh, RowMesh d D ∧ SelectedCounts d D

/-- One chosen record. A request for the graph bound is attached to the
very same padding. No comparison is imposed at unstable indices. -/
def PadRecord (x y : F) (T : Family F) (n : ℕ) (ε ρ η : ℝ)
    (compare : Prop) : Prop :=
  ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
    (d : Presentation x y P S L n), d.Regular ∧
    errors d.data x y n ≤ ε * (Module.finrank ℚ F * Orders.J n) ∧
    ∃ Y : System F (Module.finrank ℚ F) n, d.ExactFamily Y T ∧
      (SlotStable x y T → ∃ g : Padding d,
        graphPrice d T g ≤ paid d T + ρ * (Module.finrank ℚ F * Orders.J n) ∧
        (compare → GraphAt d Y T g η))

/-- When compare is False, this asks only for the fit on one feasible
batch. True adds the comparison for the same graphs. -/
def OnWindow (compare : Prop) (ρ η : ℝ) : Prop :=
  ∀ a, Window a →
  ∃ R, RootList a (a-1) R ∧ ∃ M : ℕ, M.Prime ∧
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (f : E →ₐ[ℚ] ℂ) (z : E) (u : Idx → E), Lifts (orient a (a-1)) M R f z u ∧
  ∃ (V : Idx → Family E), Best (support a (a-1)) z u V ∧
  ∃ (n : ℕ) (w : Idx → ℝ), 0 < n ∧ Even n ∧
    (∀ i, PadRecord (lhsMark u i) (rhsMark z u i) (V i) n (w i) ρ η compare) ∧
    meanDeficit z u V w ≤ 0.000001

def FitBatch : Prop := OnWindow False 0.000005 0
def GraphBatch : Prop := OnWindow True 0.000005 0.000005

/-- Weaker than GraphBatch. Keep the signed mean, with the signed transfer
allowances w. No individual graph is asked to pay the average rate. -/
def MeanGraph : Prop :=
  ∀ a, Window a →
  ∃ R, RootList a (a-1) R ∧ ∃ M : ℕ, M.Prime ∧
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (f : E →ₐ[ℚ] ℂ) (z : E) (u : Idx → E), Lifts (orient a (a-1)) M R f z u ∧
  ∃ (V : Idx → Family E), Best (support a (a-1)) z u V ∧
  ∃ (n : ℕ) (w ρ η : Idx → ℝ), 0 < n ∧ Even n ∧
    (∀ i, PadRecord (lhsMark u i) (rhsMark z u i) (V i) n (w i) (ρ i) (η i) True) ∧
    meanDeficit z u V w ≤ 0.000001 ∧
    meanDeficit z u V (fun i => ρ i + η i) ≤ 0.000010

#check Bands
#check Counts
#check CostCuts
#check FitBatch
#check GraphBatch
#check MeanGraph
end
end Erdos366.DMap
