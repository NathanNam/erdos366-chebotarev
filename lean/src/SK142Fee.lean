import SK141Joint

/-! Spectral 12572–12585. Archimedean marker contribution for X only.
Current pieces retain the finite grouped fee, before any limit in G. -/
namespace Erdos366.Skeleton.Calibration
open scoped Classical
open NumberField OAI.NumberTheory.Beal
open Erdos366.LeafScale Erdos366.Skeleton.Depths
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 9200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n) (p : Plan d G)

/-- Spectral 3140–3149. The argument is upper divided by lower frequency. -/
def modePsi (s : ℝ) : ℝ :=
  (s * (1 - Real.eulerMascheroniConstant + Real.log (s / (s-1))) +
    Real.log (s-1)) / (2 * (s-1))

/-- Mode M averages a logarithm over embeddings after averaging the square
over all X assignments for the given coordinate. -/
def oldCharge (a : Fin p.A) (c : Current d) (b : Fin (batch G))
    (z : L × Gal(E/ℚ) × Band) : ℝ :=
  let J := expanded d z.1 z.2.2 1 one_pos G
  let t := p.pkt a (onX d c)
  p.κ₀ * (p.tag z.1).mass * (1/J.lo - 1/J.hi) *
    ((∑ φ : E →+* ℂ,
      let s := (∑ w : Assign d p (onX d),
        ‖φ (z.2.1 (t.leaf z.1 b (w (a,c)) : E))‖^2) /
          Fintype.card (Assign d p (onX d))
      Real.log (Real.sqrt (1+s)) + modePsi (J.hi / J.lo)) / Module.finrank ℚ E)

/-- Check this for the selected G, before the group formula is used. -/
def currentSeparated : Prop :=
  ∀ (i : ↥d.positiveMass) (l : L) (g : Gal(E/ℚ)) (I J : Band),
    (l,g,I) ∈ p.current i → (l,g,J) ∈ p.current i → I ≠ J →
      let A := expanded d l I p.κ₀ p.pos G
      let B := expanded d l J p.κ₀ p.pos G
      A.hi ≤ B.lo ∨ B.hi ≤ A.lo

/-- Reciprocal relative endpoints [q_i,p_i] on the enlarged band. -/
def reciprocal (z : L × Gal(E/ℚ) × Band) : ℝ × ℝ :=
  let J := expanded d z.1 z.2.2 p.κ₀ p.pos G
  (p.κ₀ / J.hi, p.κ₀ / J.lo)

def rawOne (D : ℝ × ℝ) : ℝ :=
  let m := D.2 - D.1
  (1 - Real.eulerMascheroniConstant) * m + D.2 * Real.log D.2 -
    D.1 * Real.log D.1 - m * Real.log m

def rawBetween (D F : ℝ × ℝ) : ℝ :=
  let g := fun t : ℝ => |t| * Real.log |t|
  g (F.2-D.1) - g (F.2-D.2) - g (F.1-D.1) + g (F.1-D.2)

variable [IsGalois ℚ E]

/-- A(J) at one embedding. Distinct ordered pairs occur twice. -/
def rawAt (U : Labels E L) (φ : E →+* ℂ) : ℝ :=
  ((∑ z ∈ U, rawOne (reciprocal d p z)) -
    (∑ z ∈ U, ∑ w ∈ U,
      let D := reciprocal d p z
      let F := reciprocal d p w
      if z = w then 0
      else if z.2.1 = w.2.1 then rawBetween D F
      else if z.2.1 = partner φ w.2.1 then rawBetween D (-F.2,-F.1)
      else 0) / 2) / 2

def rmsCap (a : Fin p.A) (i : ↥d.positiveMass) (l : L) : ℝ :=
  max (Real.exp (omega d p a (.inl i) l + GainLink.fieldDisc E / 2 -
    Real.log (2 * Real.pi * Real.exp 1) / 2)) (Real.sqrt (squareMean d p a (.inl i) l))

def jointConstant : ℝ :=
  Real.sqrt ((11 + 3 * Real.sqrt 17) / 2) * Real.exp ((Real.sqrt 17 - 3) / 4)

/-- Spectral 3323–3328. The list carries every piece on leaf l with
the original label. No additional charge for empty lists. -/
def currentCharge (a : Fin p.A) (i : ↥d.positiveMass) (l : L) : ℝ :=
  let U := (p.current i).filter (fun z => z.1 = l)
  let R := ∑ z ∈ U, ((reciprocal d p z).2 - (reciprocal d p z).1)
  let A := (∑ φ : E →+* ℂ, rawAt d p U φ) / Module.finrank ℚ E
  let Y := rmsCap d p a i l
  let t := Real.sqrt (1+Y^2)
  if U.Nonempty then
    (p.tag l).mass * batch G *
      (A + R / 2 * Real.log (t^2 + jointConstant * ((U.card : ℝ) - 1) * t))
  else 0

/-- Finite total divided by the same denominator as the test values. -/
def archFee : ℝ :=
  ((∑ a, ∑ c : Current d, ∑ b, ∑ z ∈ p.old a, oldCharge d p a c b z) +
    (∑ a, ∑ i, ∑ l, currentCharge d p a i l)) / normalizer (first d p)

end
end Erdos366.Skeleton.Calibration
