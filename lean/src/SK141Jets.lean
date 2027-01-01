import SK140Cost
import CM11Loaded

/-! Spectral 7.4(1), one padded presentation on X alone. The two marker tests
are arguments to be made from the packet, not freely chosen witnesses. -/
namespace Erdos366.Skeleton.Calibration
open scoped Classical
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.LeafScale Erdos366.Skeleton.Depths
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8400
attribute [local instance] Erdos366.Columns.library_profiles
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

/-- Full active leaf pattern, not just the summed orders. Mesh
representatives use left-closed, right-open cells. -/
def sameMarks (g : Gal(E/ℚ)) (a b : ℕ) : Prop :=
  ∀ i : ↥d.positiveMass, ∀ l : L,
    d.marked i.val l g (d.mesh.z a) ↔ d.marked i.val l g (d.mesh.z b)

/-- Maximal runs of equal marking vectors have endpoints in the mesh.
Positive order for the selected row is required separately. -/
def markRun (g : Gal(E/ℚ)) (a b : ℕ) : Prop :=
  a < b ∧ b ≤ d.mesh.N ∧
  (∀ j, a ≤ j → j < b → sameMarks d g a j) ∧
  (0 < a → ¬ sameMarks d g a (a-1)) ∧
  (b < d.mesh.N → ¬ sameMarks d g a b)

def jetLoss : ℝ := (3:ℝ) ^ (Finset.univ.sup d.depth)

variable [IsGalois ℚ E] {G : ℕ} (r : Readings E (Padded d ⊕ Coord n S) G)

/-- The actual quotient reading. Apply g inside arithmetic, once.
Precision and root index belong to the request, not the packet. -/
def jetReading {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
    (g : Gal(E/ℚ)) (j prec root : ℕ) (B : Set ℝ) (h : ℝ) (w : r.Ω → 𝓞 E) :
    Read Z.series (fun _ => r.env) :=
  (Erdos366.Rho.arithmetic Z r.out (Erdos366.SplitDigits.incl v) g 0 j prec root
    (OAI.NumberTheory.Beal.Profile.rise 0 h B)).read
      (fun _ z => modO (v.resPrime.val^prec) (w z))

/-- Supply is order on readings in the same assignment environment.
The right side for the first inequality uses only this output's markers.
For the primed coordinate, use the corresponding one-hot row of literal. -/
def jetSupply (κ₀ : ℝ)
    (own : Fin r.A → ↥d.positiveMass → ℝ → WindowPrice.Test E r.env)
    (allMarkers : ℝ → WindowPrice.Test E r.env) : Prop :=
  ∀ (v : FinPlace E) (κ : ℝ), 0 < κ → ∀ (Z : ScaledModel v κ),
    ∀ s T : ℝ, 0 < s → 0 ≤ T → T ≤ s * (G:ℝ)^300 →
    ∀ (g : Gal(E/ℚ)) (a b : ℕ), markRun d g a b →
    ∀ i : ↥d.positiveMass,
    let j := counts d.marked i.val g (d.mesh.z a)
    0 < j →
    let B := Set.Icc (κ₀ / κ * d.mesh.z a) (κ₀ / κ * d.mesh.z b)
    let h := T / jetLoss d
    ∀ N prec root : ℕ, 1 ≤ N → Fintype.card L + N - 1 ≤ prec → prec < root →
      κ₀ / κ * d.mesh.z b * h ≤ Erdos366.Rho.top v.resPrime N prec root →
      ∀ (α : Fin r.A) (k : Fin (batch G)),
        let c : Padded d ⊕ Coord n S := Sum.inl (Sum.inl i)
        let bg := WindowPrice.Test.scale s r.background
        jetReading d r Z g j prec root B h (r.value α k c) ≤
          WindowPrice.Test.read Z (bg + own α i T) ∧
        jetReading d r Z g j prec root B h
            (literal r α k (fun t => if c = t then 1 else 0)).x ≤
          WindowPrice.Test.read Z (bg + allMarkers T)

end
end Erdos366.Skeleton.Calibration
