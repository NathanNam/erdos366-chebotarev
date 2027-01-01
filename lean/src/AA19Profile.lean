import AA19Precision

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
attribute [local instance] Erdos366.Columns.library_profiles
variable [Fintype β] [Fintype γ]
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {l d m : ℕ} (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (A : Family v.resPrime β) (c : ℝ → γ) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ) (a : β → Fin m → 𝓞 E)
    (P : ℕ) (M : Matrix (Fin m) (Fin m) (𝓞 E)) (F : Coordinates v.resPrime E m)
    (t : Cell A true γ → Fin m → Tilt v.resPrime) (x : Cell A true γ → Tilt v.resPrime)
local notation "Y" => (fun _ => Fin m → ModO E (v.resPrime.val ^ (l+1)))

def fromPieces (A : Family p β) (c : ℝ → γ) (h : Cell A true γ → ℝ) (j : β) :=
  high (fiber A true γ j) (fun z => shifted p z.2.val.1 (piece c z.1) (h z.1))

def onBase (A : Family p β) (c : ℝ → γ) (h : Cell A true γ → ℝ) :=
  high Finset.univ (fun i => Columns.level (piece c i) (h i))

def tag (e : E →+* ℂ_[v.resPrime]) (g : β → E ≃ₐ[ℚ] E) (j : β) :=
  branchOf (v := v) e (g j)

def totalStep (A : Family p β) (c : ℝ → γ) (b : β → Fontaine.Branch p E)
    (q : β → ℕ) (a : β → Fin m → 𝓞 E) (P : ℕ) (F : Coordinates p E m)
    (t : Cell A true γ → Fin m → Tilt p) (x : Cell A true γ → Tilt p) :=
  ∑ i : Cell A true γ,
    (nu p (x i) * ∑ z : i.val, (q z.val.2 : ℝ) -
     finiteCost (slot A true b i) (entries A true q i) P
       (rowsOver p (entries A true a i)) F (t i) (x i)) * width (piece c i)

def sectorGain (Z : ScaledModel v κ) (I : Sector) (L d : ℕ)
    (e : E →+* ℂ_[v.resPrime]) (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (a : β → Fin m → 𝓞 E) (P : ℕ) (M : Matrix (Fin m) (Fin m) (𝓞 E))
    (b : ℝ) (U : List β) (W : Fin m → ℝ → ℝ) (R : β → ℝ → ℝ) :=
  let G := flagRead Z I L d M (up b) W
  let J := rowRead Z I L d e g q a b R U
  (G ⊔ J.pull (up b) (times (fun _ => Fin m → ModO E (v.resPrime.val ^ L)) P)).cap (up b) -
    G.cap (up b)

end
end Erdos366.Cells
