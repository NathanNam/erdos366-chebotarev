import SK143End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)

variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G) (l k : ℕ)

def reserveTop (r : Readings E (Current d) G) (pr : Finset Nat.Primes) :=
  base r pr l + deeper r pr l k

def extensionLength : ℝ :=
  let Z := spare d a
  Fintype.card (Current d) * (Module.finrank ℚ E : ℝ) *
    Real.log ((modulus b.pr (l+k) : ℝ) / modulus b.pr l) *
    ((∑ α, ((G:ℝ)^250 - Z.floor α)) / Z.A)

def labLeft (P : WindowPrice.TestPrice E) : ℝ :=
  Calibration.net (first d a) P (changed d b t U a l p v) +
    Calibration.net (spare d a) P (reserveTop d l k (spare d a) b.pr) -
    (extensionLength d b a l k - overlap d b t p v)

def labRight (P : WindowPrice.TestPrice E) : ℝ :=
  Calibration.net (XZ d a) P (mixedTest d a b.pr l (localBasis d b p v) (localDepth d b t U p v))

/-- Only the actual fixed probes remain in this inequality after
the choice of a common reading has been eliminated. -/
def perLab : Prop :=
  ∀ Z : ScaledModel v.val a.κ₀,
    labLeft d b t U p v a l k Z.testPrice ≤ labRight d b t U p v a l Z.testPrice

theorem toSystem (sys : WindowPrice.System E) (h : perLab d b t U p v a l k) :
    labLeft d b t U p v a l k (sys.W v.val a.κ₀) ≤
    labRight d b t U p v a l (sys.W v.val a.κ₀) := by
  have h₁ : WindowPrice.TestPrice.Aff (labLeft d b t U p v a l k) := by
    unfold labLeft Calibration.net
    exact ((((WindowPrice.TestPrice.Aff.cost _).sub (.cost _)).div_const _).add
      (((WindowPrice.TestPrice.Aff.cost _).sub (.cost _)).div_const _)).sub (.const _)
  have h₂ : WindowPrice.TestPrice.Aff (labRight d b t U p v a l) := by
    unfold labRight Calibration.net
    exact ((WindowPrice.TestPrice.Aff.cost _).sub (.cost _)).div_const _
  exact (sys.W_transfer v.val a.pos).le h₁ h₂ h

def changeOfBase (sys : WindowPrice.System E) : ℝ :=
  observedBase (spare d a) b.pr (sys.W v.val a.κ₀) l - zCost d b a sys l

def changeOfTop (sys : WindowPrice.System E) : ℝ :=
  reserveError (spare d a) b.pr (sys.W v.val a.κ₀) l k

theorem addBack (sys : WindowPrice.System E) (h : perLab d b t U p v a l k) :
    overlap d b t p v + changeOfTop d b p v a l k sys + changeOfBase d b p v a l sys ≤
      warmShare d b t U a sys p v l := by
  let P := sys.W v.val a.κ₀
  let r := spare d a
  have e : Calibration.net r P (reserveTop d l k r b.pr) =
      changeOfTop d b p v a l k sys + extensionLength d b a l k +
        observedBase r b.pr P l := by
    unfold Calibration.net reserveTop changeOfTop extensionLength reserveError observedBase
    dsimp only [P,r]
    ring
  have hu := toSystem d b t U p v a l k sys h
  unfold labLeft at hu
  rw [e] at hu
  unfold warmShare changeOfBase
  change _ ≤ labRight d b t U p v a l P - _ - _
  unfold P at *
  linarith only [hu]

end
end Erdos366.Skeleton.Neutral
