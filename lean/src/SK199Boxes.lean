import SK199Pole
import SK199Flag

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


open Erdos366.Skeleton.ShortRows Global366.SymStep Global366.GainLink.Packet Erdos366.DMap
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

/-- The one-dimensional part at the base order b. There is no
Galois label on its profile. -/
def offsetScalar199 (D : Mesh) (n : ℕ) (s ρ η : ℝ) (z : E) : Prop :=
  z ≠ 0 ∧
  (∀ p : Nat.Primes, ∀ v : PPlace E p.val,
    ((¬∃ m, ShortRows.resonant D s ρ p m) → v.val.abv z ≤ 1) ∧
    ∀ m, ShortRows.resonant D s ρ p m → v.val.abv z ≤
      (p.val:ℝ)^(offsetOrder E n 1 ((D.z m + D.z (m+1))/2))) ∧
  ∀ τ : E →ₐ[ℚ] ℂ, ‖τ z‖ ≤ Real.exp (s*(-(R (offsetOrder E n)/(Module.finrank ℚ E:ℝ))+η/4))

/-- A pair of nonproportional rows expressed in the two bases of
Spectral 12320–12328. No high-degree basis is included. -/
def shortPair199 (s ρ ε : ℝ) (U : Quad E) : Prop :=
  U.det ≠ 0 ∧
  (∀ p : Nat.Primes, ∀ v : PPlace E p.val,
    ((T p v).w ≠ 0 → ∃ V, U = compose199 V (flagPair199 T p v σ) ∧ flagBox199 T p v s ρ V) ∧
    (∀ m, ShortRows.resonant D s ρ p m →
      let g := (frob v.val)⁻¹ * σ
      let u := (D.z m + D.z (m+1))/2
      ∃ V, mapFour199 (algebraMap E v.place.Completion) U =
        compose199 V (resonantPair199 d p v σ g) ∧ poleBox199 p v (markOrder E g u) V) ∧
    ((T p v).w = 0 → (¬∃ m, ShortRows.resonant D s ρ p m) →
      v.val.abv U.a ≤ 1 ∧ v.val.abv U.b ≤ 1 ∧ v.val.abv U.c ≤ 1 ∧ v.val.abv U.d ≤ 1)) ∧
  ∀ τ : E →ₐ[ℚ] ℂ,
    let L := Real.exp (s*(-(2:ℝ)/3+ε))
    ‖τ U.a‖ ≤ L ∧ ‖τ U.b‖ ≤ L ∧ ‖τ U.c‖ ≤ L ∧ ‖τ U.d‖ ≤ L

omit [IsGalois ℚ E] [Fintype S] in
theorem weightDetect199 (hn : 0 < n) (p : Nat.Primes) (v : PPlace E p.val) :
    (∀ i, weight T n (none : Option S) p v i = 0) ↔ (T p v).w = 0 := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  constructor
  · intro h
    have hzero := h (0 : Fin (n+1))
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hlog := Real.log_pos hp
    change (T p v).w * Real.log p.val * ((↑(0:ℕ):ℝ) - (n:ℝ)/2) = 0 at hzero
    rw [Nat.cast_zero,zero_sub] at hzero
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right
      (neg_ne_zero.mpr (by positivity)))).resolve_right hlog.ne'
  intro hw i
  simp [ShortRows.weight,hw]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.offsetScalar199
#print axioms Erdos366.Skeleton.Neutral.shortPair199
#print axioms Erdos366.Skeleton.Neutral.weightDetect199
