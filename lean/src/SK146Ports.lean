import SK146Tap
import SK146Price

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
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
variable (Z : ScaledModel v.val a.κ₀) (m : ℕ) [NeZero m]

def extraMod (pr : Finset Nat.Primes) (p : Nat.Primes) (l k : ℕ) :=
  modulus pr l * p.val ^ k

theorem extraPositive (pr : Finset Nat.Primes) (p : Nat.Primes) (l k : ℕ) :
    0 < extraMod pr p l k :=
  mul_pos (modulusPositive pr l) (pow_pos p.property.pos k)

theorem extraDivides (pr : Finset Nat.Primes) (p : Nat.Primes) (l k : ℕ) (hp : p ∈ pr) :
    extraMod pr p l k ∣ modulus pr (l+k) := by
  unfold extraMod modulus
  rw [pow_add]
  exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun q : Nat.Primes => q.val) hp) _)

/-- The two upper probes whose construction is still required. -/
structure PairProbes where
  jets : Places d a → TupleProbe d p v a Z m
  flags : Places d a → TupleProbe d p v a Z m

variable (hp : p ∈ b.pr) (h : modulus b.pr (l+k) ∣ m) (y₀ : PairProbes d p v a Z m)

/-- The short and long prefix and extra-digit taps are fixed by the
stage and quotient. We choose the extension and extra digit counts equal. -/
def actualParts (hp : p ∈ b.pr) (h : modulus b.pr (l+k) ∣ m)
    (y₀ : PairProbes d p v a Z m) : Parts d p v a Z m :=
  letI : NeZero (modulus b.pr l) := ⟨(modulusPositive _ _).ne'⟩
  letI : NeZero (modulus b.pr (l+k)) := ⟨(modulusPositive _ _).ne'⟩
  letI : NeZero (extraMod b.pr p l k) := ⟨(extraPositive _ _ _ _).ne'⟩
  { pre := ceilingPort d p v a Z m ((dividesLater b.pr l k).trans h)
    jets := y₀.jets
    flags := y₀.flags
    extra := fun j => prefixPort (Current d) Z.series a.out
      ((extraDivides b.pr p l k hp).trans h) (a.floor j.1) (a.floor j.1 + U)
    top := ceilingPort d p v a Z m h }

theorem topActual :
    topRepresents d b p v a l k Z m (actualParts d b U p v a l k Z m hp h y₀) := by
  let : NeZero (modulus b.pr (l+k)) := ⟨(modulusPositive _ _).ne'⟩
  exact ceilingSupplies d b p v a l k Z m h

def roomAt : Prop := ∀ i, a.floor i + max 0 U < (G:ℝ)^250

theorem portOrder (ht : roomAt d U a) (j : Places d a) :
    let r := actualParts d b U p v a l k Z m hp h y₀
    r.pre j ⊔ r.extra j ≤ r.top j := by
  let : NeZero (modulus b.pr l) := ⟨(modulusPositive _ _).ne'⟩
  let : NeZero (modulus b.pr (l+k)) := ⟨(modulusPositive _ _).ne'⟩
  let : NeZero (extraMod b.pr p l k) := ⟨(extraPositive _ _ _ _).ne'⟩
  have hu : a.floor j.1 + U ≤ (G:ℝ)^250 :=
    (add_le_add le_rfl (le_max_right (0:ℝ) U)).trans (ht j.1).le
  exact sup_le
    (port_le (E := E) (Current d) Z.series a.out (dividesLater b.pr l k) h
      (a.floor j.1) (le_refl ((G:ℝ)^250)))
    (port_le (E := E) (Current d) Z.series a.out (extraDivides b.pr p l k hp) h
      (a.floor j.1) hu)

theorem exactIncrement (ht : roomAt d U a) (j : Places d a) :
    let r := actualParts d b U p v a l k Z m hp h y₀
    (r.top j).len - (r.pre j).len =
      Asymptotic.const Z.U (a.out.mass * topUnit d b a l k j.1) := by
  let : NeZero (modulus b.pr l) := ⟨(modulusPositive _ _).ne'⟩
  let : NeZero (modulus b.pr (l+k)) := ⟨(modulusPositive _ _).ne'⟩
  have hi : a.floor j.1 ≤ (G:ℝ)^250 :=
    (le_add_of_nonneg_right (le_max_left (0:ℝ) U)).trans (ht j.1).le
  exact portDifference (E := E) (Current d) Z.series a.out
    ((dividesLater b.pr l k).trans h) h hi

end
end Erdos366.Skeleton.Neutral
