import SK146Ports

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

variable (hp : p ∈ b.pr) (h : modulus b.pr (l+k) ∣ m) (y₀ : PairProbes d p v a Z m)

/-- The only remaining length bound, at the actual meet. -/
def meetLower : Prop :=
  let r := actualParts d b U p v a l k Z m hp h y₀
  ∀ j : Places d a,
    Asymptotic.const Z.U (a.out.mass * overlap d b t p v) ≤
      (sharedProbe d p v a Z m r j).len - (r.pre j).len

theorem toLengths (ht : roomAt d U a)
    (hi : meetLower d b t U p v a l k Z m hp h y₀) :
    lengths d b t p v a l k Z m (actualParts d b U p v a l k Z m hp h y₀) := by
  intro j
  exact ⟨portOrder d b U p v a l k Z m hp h y₀ ht j,
    (exactIncrement d b U p v a l k Z m hp h y₀ ht j).le, hi j⟩

def portData (hp : p ∈ b.pr) : Prop :=
  reservePresent d b t U p v a l Z ∧ recoverFirst d b t U p v a l Z ∧
  ∃ (m : ℕ) (_hm : NeZero m) (h : modulus b.pr (l+k) ∣ m)
    (y₀ : PairProbes d p v a Z m),
    twoInputs d b t U p v a l Z m (actualParts d b U p v a l k Z m hp h y₀) ∧
    meetLower d b t U p v a l k Z m hp h y₀

theorem toProbeData (ht : roomAt d U a)
    (hi : portData d b t U p v a l k Z hp) :
    probeData d b t U p v a l k Z := by
  obtain ⟨hr,hs,m₁,hm₁,h₁,y₁,htwo,hlo⟩ := hi
  exact ⟨hr,hs,m₁,hm₁,h₁,actualParts d b U p v a l k Z m₁ hp h₁ y₁,htwo,
    topActual d b U p v a l k Z m₁ hp h₁ y₁,
    toLengths d b t U p v a l k Z m₁ hp h₁ y₁ ht hlo⟩

variable (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G)

def portTail (hp : p ∈ b.pr) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ᶠ G : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
    ∀ Z, portData d b t U p v (q G) l k Z hp

theorem toProbeTail (hc : calibrated d b U sys q) (hi : portTail d b t U p v q hp) :
    probeTail d b t U p v q := by
  obtain ⟨k₁,hk,hj⟩ := hi
  refine ⟨k₁,hk,?_⟩
  filter_upwards [hj,growth d (max 0 U) q hc.2.1.1] with K hk hg
  intro i ha hb W
  exact toProbeData d b t U p v (q K) i k₁ W hp hg.2 (hk i ha hb W)

end
end Erdos366.Skeleton.Neutral
