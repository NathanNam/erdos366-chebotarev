import AA19Integral

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.Flag Erdos366.Bands
open Erdos366.Columns Erdos366.Diagonal
variable [Fintype β] [Fintype γ] (A : Family p β) (pad : Bool) (c : ℝ → γ)
    {E : Type} [Field E] [NumberField E] {m : ℕ}
variable [IsGalois ℚ E] (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (a : β → Fin m → 𝓞 E) (F : Coordinates p E m) (w : Fin m → ℝ) (P : ℕ) (H : ℝ)

/-- Evaluate at the actual aligned list of pairs, not a choice of representative. -/
def localTrunc (s : Set (ℤ × β)) [Fintype s] (u : ℝ) : ℝ :=
  realCost (fun z : s => (z.val.1,g z.val.2)) (fun z => q z.val.2) P
    (fun z => a z.val.2) F (fun j => u*w j) (u*H)

def truncation (u : ℝ) : ℝ :=
  if hu : u ∈ base p then
    let := (pattern_finite A hu).fintype
    localTrunc g q a F w P H (pattern A u) u
  else 0

omit [Fintype β] in
theorem trunc_eq {s t : Set (ℤ × β)} [hs : Fintype s] [ht : Fintype t] (h : s = t) (u : ℝ) :
    localTrunc g q a F w P H s u = localTrunc g q a F w P H t u := by
  subst t
  cases Subsingleton.elim hs ht
  rfl

/-- Spectral 7951–7954. The assembly includes the dependent-row case.
The refinement c is absent from the left side. -/
theorem trunc_integral (hc : ∀ y, MeasurableSet {u | c u = y}) :
    IntegrableOn (fun u => truncation A g q a F w P H u / u^2) (base p) ∧
    (∫ u in base p, truncation A g q a F w P H u / u^2) =
      ∑ i : Cell A pad γ, ∫ u in piece c i,
        realCost (slot A pad g i) (entries A pad q i) P (entries A pad a i) F
          (fun j => u*w j) (u*H) / u^2 := by
  refine integrate A pad c hc _ _ (fun i =>
    integrable_piece (slot A pad g) (entries A pad q) (entries A pad a) F
      (piece c) w (band_piece hc i) P H) ?_
  intro i u hu
  dsimp only [truncation]
  rw [dite_eq_left hu.1.1]
  let := (pattern_finite A hu.1.1).fintype
  exact congrArg (fun x => x / u^2) (trunc_eq g q a F w P H
    (show pattern A u = i.val from hu.1.2) u)

end
end Erdos366.Cells
