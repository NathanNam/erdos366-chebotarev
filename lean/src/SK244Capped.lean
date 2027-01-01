import SK244Pool
import SK244Charge
import SK244Local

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


open Finset
open scoped BigOperators
variable (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L)

/-- Two labels that are paired at every embedding. The adjustment f
is the quadratic surplus minus the realized logarithmic gain. -/
theorem capped244 (z w : L × Gal(E/ℚ) × Band) {q t m n : ℝ}
    (hu : (p.current i).filter (fun r => r.1 = l) = {z,w})
    (hne : z.2.1 ≠ w.2.1) (hφ : ∀ φ : E →+* ℂ, z.2.1 = partner φ w.2.1)
    (hz : reciprocal d p z = (q,q+m)) (hw : reciprocal d p w = (t,t+n))
    (hm : 0 < m) (hn : 0 < n)
    (f : (E →+* ℂ) → Fin (batch G) → (p.pkt a (.inl (.inl i))).Ω → ℝ) :
    let y := Real.sqrt (1+(rmsCap d p a i l)^2)
    (∀ φ k r, f φ k r + rawBetween (q,q+m) (-(t+n),-t)/2 <
      (m+n)/2 * Real.log (1+jointConstant/y) + (m+n)/2 *
        ((‖φ (z.2.1 (sample244 d p a i l k r))‖^2+1)/y^2 - 1)) →
    (p.tag l).mass * batch G *
      ((rawOne (q,q+m)+rawOne (t,t+n))/2 + (m+n)*Real.log y +
        (𝔼 φ, 𝔼 k, 𝔼 r, f φ k r)) < currentCharge d p a i l := by
  intro y hf
  let B := (m+n)/2 * Real.log (1+jointConstant/y) - rawBetween (q,q+m) (-(t+n),-t)/2
  have hp := pooled244 d p a i l z.2.1 (B := B) (K := (m+n)/2) (by positivity) f
    (fun φ k r => by
      have h := hf φ k r
      unfold B
      rw [sub_add_eq_add_sub]
      apply lt_sub_iff_add_lt.mpr
      exact h)
  have hy : 0 < y := zero_lt_one.trans_le (floor244 d p a i l)
  have hc : 0 < jointConstant := lt_trans (by norm_num) constantLower241
  have hlog : Real.log (y^2+jointConstant*y) = 2*Real.log y + Real.log (1+jointConstant/y) := by
    rw [show y^2+jointConstant*y = y^2*(1+jointConstant/y) by field_simp,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat]
  have he := charge244 d p a i l z w hu hne hφ hz hw
  rw [he]
  apply (mul_lt_mul_iff_right₀ (mul_pos (p.tag l).mass_pos (batch_pos G))).mpr
  change _ < _ + _ * Real.log (y^2+jointConstant*y)
  rw [hlog]
  unfold B at hp
  linarith only [hp]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.capped244
