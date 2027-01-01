import BlockMarks

/-! For these specific fixed rows, priorities and matching rule,
compatibility is necessary. Thus the obstruction concerns the
construction itself, not just a sufficient assumption for convergence. -/
namespace Global366.SlotEnergy.Component.SymBlock
open GainLink.Packet Profile366
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {K : Type} [Field K] [NumberField K] {n t : ℕ} {up : Bool}
    {x y c d Z u : K} {g₀ : Aut K} {sel : Mask n}
    {a : Positions n t up → Profile (Aut K)} {s : Residue n t up → Profile (Aut K)}
    {r : Positions n t up → K}

def Correct (x y c d : K) (g₀ : Aut K) (sel : Mask n)
    (a : Positions n t up → Profile (Aut K)) (s : Residue n t up → Profile (Aut K))
    (r : Positions n t up → K) : Prop :=
  ∀ (g : Aut K) (v : ℝ), 0 < v →
    Adapted (priorities n (priority n t up)) (scaledRows sel x y c d g₀ r).row
      (fun i => a i g v) (frame n t up x y c d g).row (finalOrders s n g v)

theorem correct_iff (σ : K →+* ℂ) (hd : x*d-y*c=1) (fit : Fits sel a s)
    (hr : ∀ i, r i ≠ 0) :
    Correct x y c d g₀ sel a s r ↔ Compatible x y c d g₀ s := by
  constructor
  · intro h g v hv k hk b
    obtain ⟨q,hq,ho⟩ := fit g v hv
    have hx := (scaled_slot σ g₀ hd sel q r hr).2
    rw [hq,ho] at hx
    exact (hx k hk b).symm.trans (h g v hv k hk b)
  · intro h
    exact (makePlan σ hd fit h r hr).grades

theorem obstruction [IsGalois ℚ K] (φ : K →+* ℂ) (hnr : notReal (φ Z) (φ u))
    (hn : 0 < n) (hd : (1-u)*d-(Z-Z^2*u)*c=1) (fit : Fits sel a s)
    (hr : ∀ i, r i ≠ 0) (g₀ : Aut K) :
    ¬Correct (1-u) (Z-Z^2*u) c d g₀ sel a s r :=
  fun h => no_fixed_heads s hn φ hnr g₀ ((correct_iff φ hd fit hr).mp h)

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms correct_iff
#print axioms obstruction
