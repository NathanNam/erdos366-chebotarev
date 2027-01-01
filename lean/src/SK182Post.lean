import SK182FlagProbes
import SK178Actual

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet
open Global366.RealLocal Erdos366.SourceLists
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8900

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (b : Stage d)

open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles

section
variable {r r' m : ℕ} [NeZero m] [NeZero r] [NeZero r'] {ι : Type} {s : Ultrafilter ι}
    (A : Series s) (I : Sector) (a H : ℝ)

omit [IsGalois ℚ E] in
/-- Equality of numerical moduli suffices even if the reductions were
obtained by different divisibility proofs. -/
theorem samePort182 (hr : r ∣ m) (hr' : r' ∣ m) (he : r = r') :
    prefixPort (E := E) (Current d) A I hr a H =
      prefixPort (Current d) A I hr' a H := by
  subst r'
  rfl
end

variable {G : ℕ} (U : ℝ) (p : Nat.Primes) (v : PPlace E p.val)
    (a : Plan d G) (l k : ℕ) (Z : ScaledModel v.val a.κ₀)
    (u : ℕ) [NeZero (modulus b.pr l)] [NeZero (modulus b.pr l * u)]
    (hp : p ∈ b.pr) (h : modulus b.pr (l+k) ∣ modulus b.pr l * u)
    (y₀ : PairProbes d p v a Z (modulus b.pr l * u)) (j : Places d a)

local notation "dimX" => Fintype.card (Padded d)
local notation "dimY" => Fintype.card (Coord n S)

/-- The old prefix is read to the top of the current stage. -/
theorem pre182 :
    (Prefix.known Z.series a.out (up (a.floor j.1))
        (up (a.floor j.1 + ((G:ℝ)^250 - a.floor j.1)))
        (Prefix.coord (Fin (dimX + dimY)) (Prefix.red E (dvd_mul_right (modulus b.pr l) u)))).pull
      (up (a.floor j.1)) (fun _ => perm182 d b (modulus b.pr l * u)) =
    (actualParts d b U p v a l k Z _ hp h y₀).pre j := by
  rw [unperm182,show a.floor j.1 + ((G:ℝ)^250 - a.floor j.1) = (G:ℝ)^250 by ring]
  rfl

/-- The final reduction retains exactly the additional k powers of p.
Neither the modulus for a different prime nor the full enlarged prefix
is substituted for it. -/
theorem post182 (hs : v.val.resPrime.val ^ k ∣ u)
    (y₀ : PairProbes d p v a Z (modulus b.pr l * u)) (j : Places d a) :
    (Prefix.known Z.series a.out (up (a.floor j.1)) (up (a.floor j.1 + U))
        (Prefix.coord (Fin (dimX + dimY)) (Prefix.red E (mul_dvd_mul_left (modulus b.pr l) hs)))).pull
      (up (a.floor j.1)) (fun _ => perm182 d b (modulus b.pr l * u)) =
    (actualParts d b U p v a l k Z _ hp h y₀).extra j := by
  rw [unperm182]
  let : NeZero (extraMod b.pr p l k) := ⟨(extraPositive _ _ _ _).ne'⟩
  exact samePort182 d Z.series a.out (a.floor j.1) (a.floor j.1 + U)
    (mul_dvd_mul_left (modulus b.pr l) hs) ((extraDivides b.pr p l k hp).trans h)
    (congrArg (fun q : ℕ => modulus b.pr l * q ^ k) v.property)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.samePort182
#print axioms Erdos366.Skeleton.Neutral.pre182
#print axioms Erdos366.Skeleton.Neutral.post182
