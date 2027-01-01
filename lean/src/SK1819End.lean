import SK1817End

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


open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.RunFactors
open Erdos366.DigitPrice Erdos366.DigitLifts
open scoped NumberField
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
omit [IsGalois ℚ E]

variable {p : ℕ} [Fact p.Prime] (sp : Split E p) (v : PPlace E p) (g : Gal(E/ℚ))

def single1819 (m : Multiplier E) (d : ZMod p → 𝓞 E) : Section1817 E where
  toMultiplier := m
  A := ZMod p
  lift := d

theorem local1819 (m : Multiplier E) (d : ZMod p → 𝓞 E)
    (dvd : m.value ∣ (p : 𝓞 E)) (label : ∀ a, coord sp v g (d a) = a)
    (bound : ∀ a (σ : E →+* ℂ), ‖σ (d a)‖ ≤ fieldCost E * p) :
    ready1817 sp v {g} (single1819 m d) := by
  let B := (↑({g} : Finset Gal(E/ℚ)) : Type)
  let g₀ : B := ⟨g,Finset.mem_singleton_self _⟩
  have unique (i : B) : i = g₀ := Subtype.ext (Finset.mem_singleton.mp i.property)
  let e : ZMod p ≃ (B → ZMod p) :=
    { toFun := fun a _ => a
      invFun := fun f => f g₀
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => congrArg f (unique i).symm }
  refine ⟨dvd,bound,e,?_⟩
  intro a i
  rw [unique i]
  exact label a

theorem initial1819 (d : ZMod p → 𝓞 E) {n : ℕ} (L : Set (Fin n → 𝓞 E)) :
    clear1817 sp v {g} (single1819 (rational E p (Fact.out : p.Prime).pos) d) L := by
  intro x _ j k _
  change coord sp v k ((p : 𝓞 E) * x j) = 0
  rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]

theorem later1819 (d : ZMod p → 𝓞 E) {n : ℕ} (L : Set (Fin n → 𝓞 E))
    (quiet : ∀ x ∈ L, ∀ j, coord sp v g (x j) = 0) :
    clear1817 sp v {g} (single1819 ⟨1,one_ne_zero⟩ d) L := by
  intro x hx j k hk
  have eq := Finset.mem_singleton.mp hk
  subst k
  change coord sp v g (1 * x j) = 0
  rw [one_mul]
  exact quiet x hx j

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.single1819
#print axioms Erdos366.Skeleton.Neutral.local1819
#print axioms Erdos366.Skeleton.Neutral.initial1819
#print axioms Erdos366.Skeleton.Neutral.later1819
