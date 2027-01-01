import SK143Split
import SK143Terms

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

variable (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G)
  (p : Nat.Primes) (v : PPlace E p.val)

/-- Spectral 13314–13361, after the capacities have been bounded but
with the reduced-depth error still included. Only the average is used. -/
def priorEstimate : Prop :=
  smallLE (fun G => leafHere d p v + prefixTerm d p G)
    (fun G => prefixMean G (priorBill d b (q G) sys p v))

/-- Spectral 13372–13476. No claim at each individual prefix. -/
def exchangeEstimate : Prop :=
  smallLE (fun _ => overlap d b t p v)
    (fun G => prefixMean G (warmShare d b t U (q G) sys p v))

/-- Spectral 13481–13512. This has the opposite direction. -/
def coldEstimate : Prop :=
  smallLE (fun G => prefixMean G (coldChange d b t U (q G) sys p v))
    (fun _ => coldCap d b t p v)

def smallTerms (G : ℕ) : ℝ :=
  leafHere d p v + prefixTerm d p G + graphVolume d b p v -
    graphNu d b p v - packetContactAt d p v - Module.finrank ℚ E * graphFlag d b p v

def localMean (G : ℕ) : ℝ :=
  prefixMean G (fun l => saving d b t U (q G) l sys p v)

/-- The first two errors are lower errors. The last is an upper error.
Only the first step uses a pointwise inequality at every prefix. -/
theorem onePlace (hp : p ∈ b.pr)
    (hc : combinedAt d b t U sys q)
    (hp₁ : priorEstimate d b sys q p v)
    (he : exchangeEstimate d b t U sys q p v)
    (hc₁ : coldEstimate d b t U sys q p v) :
    smallLE (smallTerms d b p v) (localMean d b t U sys q p v) := by
  intro ε hε
  have he₃ : 0 < ε/3 := by positivity
  filter_upwards [hc,hp₁ _ he₃,he _ he₃,hc₁ _ he₃] with G hG h₁ h₂ h₃
  have hh : prefixMean G (fun l => priorBill d b (q G) sys p v l +
      warmShare d b t U (q G) sys p v l - coldChange d b t U (q G) sys p v l) ≤
      localMean d b t U sys q p v G :=
    prefix_le_of_all (fun l hl hu => fromSmall d b t U (q G) sys p v l
      (hG.2.2 l hl hu).2.2 hp)
  rw [prefix_minus,prefix_plus] at hh
  unfold smallTerms
  unfold overlap at h₂
  unfold coldCap at h₃
  linarith only [h₁,h₂,h₃,hh]

def fixedSavings (G : ℕ) : ℝ :=
  weighted E b.pr (fun p v => localMean d b t U sys q p v G)

def smallChecks : Prop :=
  ∀ p ∈ b.pr, ∀ v : PPlace E p.val,
    priorEstimate d b sys q p v ∧ exchangeEstimate d b t U sys q p v ∧
      coldEstimate d b t U sys q p v

theorem allSmall (hc : combinedAt d b t U sys q) (h : smallChecks d b t U sys q) :
    smallLE (fun G => weighted E b.pr (fun p v => smallTerms d b p v G))
      (fixedSavings d b t U sys q) := by
  apply weighted_small b.pr (smallTerms d b) (localMean d b t U sys q)
  intro p hp v
  obtain ⟨h₁,h₂,h₃⟩ := h p hp v
  exact onePlace d b t U sys q p v hp hc h₁ h₂ h₃

end
end Erdos366.Skeleton.Neutral
