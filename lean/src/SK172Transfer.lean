import SK172Bundle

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

open Global366.RealLocal
variable (sys : WindowPrice.System E)

omit [IsGalois ℚ E] in
private theorem creditTotal (K : ↥d.positiveMass → ℝ)
    (f : Fin a.A → Alphabet d → ℝ) :
    (∑ α, ∑ c, (f α c - markerCredit d K c) * batch G) =
      (∑ α, ∑ c, f α c) * batch G - (a.A:ℝ) * batch G * (∑ i, K i) := by
  simp only [← Finset.sum_mul, Finset.sum_sub_distrib, markerCredit_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

omit [IsGalois ℚ E] in
/-- Sum all the projected reading charges, adjoining the same scaled
background on each side. Transfer the resulting inequality to the
warm price and divide by the actual total output mass. -/
theorem markerRate (K : ↥d.positiveMass → ℝ) (hG : 0 < G)
    (h : ∀ (Z : ScaledModel v.val a.κ₀) (α : Fin a.A) (i : ↥d.positiveMass),
      let T := jetLoss d * (G:ℝ)^60
      ((windows d a α (.inl (.inl i)) T a.κ₀ a.pos (a.current i)).read Z).UB ⊥
        (Asymptotic.const Z.U (∑ _j : Fin (batch G),
          (markerList d a T a.κ₀ a.pos (a.current i) - K i)))) :
    (∑ i, K i) / a.out.mass ≤ markerSaving d p v a sys := by
  let T := jetLoss d * (G:ℝ)^60
  have hT : 0 ≤ T := by unfold T jetLoss; positivity
  let A := (XZ d a).background.scale (usedFraction G T ((G:ℝ)^60))
  let f := fun α c => markerList d a T a.κ₀ a.pos (now d a c) +
    markerList d a T 1 one_pos (a.old α)
  let W := sys.W v.val a.κ₀
  have hw : W.cost (beforePrefixes d a) ≤ W.cost A +
      ∑ α, ∑ c, (f α c - markerCredit d K c) * batch G := by
    apply (sys.W_transfer v.val a.pos).cost_le_of_ub
    intro Z
    have hb : (((XZ d a).markers.scale (T / (G:ℝ)^300)).read Z).UB ⊥
        (Asymptotic.const Z.U (∑ α, ∑ c, (f α c - markerCredit d K c) * batch G)) := by
      change (((∑ α, ∑ c, seenWindow d a α c).scale (T / (G:ℝ)^300)).read Z).UB _ _
      rw [scaleDouble]
      simp only [WindowPrice.Test.read_sum, map_sum]
      refine Read.UB.mono (Read.ub_finset_sup (S := fun _ => ⊥) ?_) le_rfl
        (Finset.sup_le fun _ _ => bot_le)
      intro α _
      refine Read.UB.mono (Read.ub_finset_sup (S := fun _ => ⊥) ?_) le_rfl
        (Finset.sup_le fun _ _ => bot_le)
      exact fun c _ => coordinateCharge d p v a Z T K hT hG α c (h Z α)
    have ha := hb.sup_left (A.read Z)
    rw [sup_bot_eq, ← WindowPrice.Test.read_add] at ha
    exact ha
  rw [creditTotal d a K f] at hw
  have hn : 0 < normalizer (XZ d a) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr a.many) (batch_pos G)) a.out.mass_pos
  have hcap : reducedCapacity d a id ∅ 0 T ((G:ℝ)^60) =
      ((∑ α, ∑ c, f α c) * batch G) / normalizer (XZ d a) := by
    simp only [reducedCapacity, modulus, pow_zero, Nat.cast_one, Real.log_one, mul_zero,
      zero_mul, add_zero, id_eq]
    rfl
  have he : (∑ i, K i) / a.out.mass =
      (a.A:ℝ) * batch G * (∑ i, K i) / normalizer (XZ d a) := by
    have h0 := mul_pos (Nat.cast_pos.mpr a.many : 0 < (a.A:ℝ)) (batch_pos G)
    exact (mul_div_mul_left _ _ h0.ne').symm
  unfold markerSaving
  dsimp only
  rw [he, hcap, ← sub_div, div_le_div_iff_of_pos_right hn]
  change _ ≤ _ - (W.cost (beforePrefixes d a) - W.cost A)
  linarith only [hw]

/-- Exact warm-price savings in each active leaf imply the required
finite-scale estimate with the original leaf/output sector ratios. -/
theorem markerTransfer (hG : 0 < G)
    (h : ∀ (Z : ScaledModel v.val a.κ₀) (α : Fin a.A) (i : ↥d.positiveMass),
      let T := jetLoss d * (G:ℝ)^60
      ((windows d a α (.inl (.inl i)) T a.κ₀ a.pos (a.current i)).read Z).UB ⊥
        (Asymptotic.const Z.U (∑ _j : Fin (batch G),
          ((∑ z ∈ a.current i, logSize (expanded d z.1 z.2.2 a.κ₀ a.pos G) *
            (a.tag z.1).mass * T) - ∑ l : L, (a.tag l).mass *
            (fullContactAt (d.mesh.z 0) d.mesh.M v (SlotEnergy.indicator d.marked i.val l) /
              share d l))))) :
    (∑ i : ↥d.positiveMass, ∑ l : L, ((a.tag l).mass / a.out.mass) *
      (fullContactAt (d.mesh.z 0) d.mesh.M v (SlotEnergy.indicator d.marked i.val l) /
        share d l)) ≤ markerSaving d p v a sys := by
  let K := fun i : ↥d.positiveMass => ∑ l : L, (a.tag l).mass *
    (fullContactAt (d.mesh.z 0) d.mesh.M v (SlotEnergy.indicator d.marked i.val l) / share d l)
  refine le_trans (le_of_eq ?_) (markerRate d p v a sys K hG h)
  simp only [K, Finset.sum_div, div_mul_eq_mul_div]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.markerRate
#print axioms Erdos366.Skeleton.Neutral.markerTransfer
