import SK229Scale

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



open WindowPrice
open scoped BigOperators
variable {C D : Type} [Fintype C] [Fintype D] (r : Readings E C G)
  (M : Matrix D C (𝓞 E)) (pr : Finset Nat.Primes) (l : ℕ)

omit [IsGalois ℚ E] in
/-- Multiply the mean in both indices by the number of selected
letters. The factor cancels the extra cardinal in the denominator. -/
theorem normalized229 [Nonempty D] (s t w : Fin r.A × D → ℝ) (R e : ℝ) :
    (∑ z : (Fin r.A × D) × Fin (batch G),
      r.out.mass * ((t z.1 - s z.1) * (w z.1 + R) + e)) / normalizer r =
    linear203 (fun i => Fintype.card D * w i) 0 t -
      linear203 (fun i => Fintype.card D * w i) 0 s +
        (Fintype.card D * R) * (𝔼 i, (t i - s i)) + Fintype.card D * e := by
  have hc : 0 < Fintype.card (Fin r.A × D) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos r.many Fintype.card_pos
  have hd : 0 < (Fintype.card D:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he := congrArg (fun x : ℝ => (Fintype.card D:ℝ)*x)
    (scale229 hc (by have hb := batch_pos G; exact_mod_cast hb : 0 < batch G) r.out.mass_pos s t w R e)
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at he
  rw [show (r.A:ℝ) * (Fintype.card D:ℝ) * batch G * r.out.mass =
    (Fintype.card D:ℝ) * normalizer r by unfold normalizer;ring,
    ← mul_div_assoc, mul_div_mul_left _ _ hd.ne'] at he
  refine he.trans ?_
  have hf (u : Fin r.A × D → ℝ) :
      linear203 (fun i => Fintype.card D * w i) 0 u =
        Fintype.card D * linear203 w 0 u := by
    simp only [linear203,zero_add,Finset.mul_expect]
    exact Finset.expect_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hf,hf]
  ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.normalized229
