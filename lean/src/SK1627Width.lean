import SK1547Actual
import SK1529Raw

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


open scoped NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 680000
set_option maxRecDepth 9400
variable (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) {cap W : ℝ}

theorem wordWidth1627 (t : List (Move1493Wide d G cap)) (ht : t.length < G)
    (a : Array1497Wide d p₀ t W) (z : Fin a.p.A × Alphabet d) (l : ℕ) :
    chargeWidth228 d a.p pr l (reserveDepth d p₀ G) z.1 z.2 =
      (Module.finrank ℚ E:ℝ) * (W -
        ((reserveIndex1513 d (word1509Wide d p₀ t a z)).val : ℝ) * reserveDepth d p₀ G -
          Real.log (modulus pr l)) := by
  have h := (totalWidth1513Wide d p₀ t a z.1 ⟨t.length,ht⟩ z.2).trans
    (zone1547 d a.p z.1 z.2 (reserveDepth d p₀ G))
  exact congrArg (fun r => (Module.finrank ℚ E:ℝ) * (r - Real.log (modulus pr l))) h.symm

theorem matchedWidth1627 (s t : List (Move1493Wide d G cap))
    (hs : s.length < G) (ht : t.length < G) (a : Array1497Wide d p₀ s W)
    (b : Array1497Wide d p₀ t W)
    (x : Fin a.p.A × Alphabet d) (y : Fin b.p.A × Alphabet d)
    (hw : word1509Wide d p₀ s a x = word1509Wide d p₀ t b y) (l : ℕ) :
    chargeWidth228 d a.p pr l (reserveDepth d p₀ G) x.1 x.2 =
      chargeWidth228 d b.p pr l (reserveDepth d p₀ G) y.1 y.2 := by
  rw [wordWidth1627 d p₀ pr s hs a x,wordWidth1627 d p₀ pr t ht b y,hw]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.wordWidth1627
#print axioms Erdos366.Skeleton.Neutral.matchedWidth1627
