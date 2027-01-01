import SK183ScalarMean
import SK183BandFacts

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Global366 Global366.SlotEnergy Erdos366.Skeleton.ShortRows
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

/-- At most one cell is resonant on a band of positive length. Use its
midpoint and the arithmetic label at the actual finite place. -/
def scalarQ183 (s ρ : ℝ) (v : FinPlace E) : ℕ :=
  if h : ∃ m, resonant D s ρ v.resPrime m then
    d.scalar i ((frob v)⁻¹ * σ) ((D.z h.choose + D.z (h.choose+1))/2)
  else 0

theorem scalarOn183 {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ) (v : FinPlace E)
    (m : ℕ) (hm : resonant D s ρ v.resPrime m) :
    scalarQ183 d D i σ s ρ v = d.scalar i ((frob v)⁻¹ * σ) ((D.z m + D.z (m+1))/2) := by
  have h : ∃ l, resonant D s ρ v.resPrime l := ⟨m,hm⟩
  rw [scalarQ183, dite_eq_left h, resonantUnique183 D hs hρ h.choose_spec hm]

theorem scalarOff183 (s ρ : ℝ) (v : FinPlace E)
    (h : ¬∃ m, resonant D s ρ v.resPrime m) :
    scalarQ183 d D i σ s ρ v = 0 := by
  rw [scalarQ183, dite_eq_right h]

theorem scalarLight183 (s ρ : ℝ) :
    Light (scalarCost183 (scalarQ183 d D i σ s ρ)) := by
  have hf : {v : FinPlace E | ∃ m, resonant D s ρ v.resPrime m}.Finite :=
    (finiteResonant183 D s ρ).preimage' (f := FinPlace.resPrime) fun p _ =>
      (FinPlace.finite_resPrime E p.val).subset fun _ h => congrArg Subtype.val h
  rw [light_iff_eventually, Place.eventually_iff_fin]
  filter_upwards [hf.eventually_cofinite_notMem] with v hv
  rw [scalarCost183,scalarOff183 d D i σ s ρ v hv,Nat.cast_zero,zero_mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scalarQ183
#print axioms Erdos366.Skeleton.Neutral.scalarOn183
#print axioms Erdos366.Skeleton.Neutral.scalarOff183
#print axioms Erdos366.Skeleton.Neutral.scalarLight183
