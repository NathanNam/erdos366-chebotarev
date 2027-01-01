import SK1663Offers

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


open Erdos366.BatchGate Erdos366.RingGate
open Finset
omit [IsGalois ℚ E]
variable {N : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

theorem sweep1663 {a : X → ℝ} {D₀ bound err : ℝ}
    {M : Matrix (Fin N) (Letters X Y) (𝓞 E)} {q : Fin N → ℕ}
    {R : Matrix (Fin N) (Fin N) (𝓞 E)} {U : Matrix (Fin N) (Extra X) (𝓞 E)}
    {T : Matrix (Fin N ⊕ Extra X) (Letters X Y ⊕ Extra X) (𝓞 E)}
    (hq : admissiblePrimes E G q) (ht : retained1594 G a D₀ bound err M q R U T)
    (H : ℝ) (h : Fin N → ℝ) (ha : StrictAnti h) (hh : ∀ i, 0 < h i ∧ h i < H) :
    ∃ (b : ∀ j, ∀ v : PPlace E (q j), Module.Basis (Fin N) (rf186 v.val) (Fin N → rf186 v.val))
      (w : ∀ j, PPlace E (q j) → Fin N → ℝ),
    (∀ j, ∀ v : PPlace E (q j), attached1653 v.val M R U H h j (b j v) (w j v)) ∧
    ∀ ord : (Tail X Y ⊕ Extra X) ≃ Fin (Fintype.card (Tail X Y ⊕ Extra X)),
    ∃ f : ∀ j, PPlace E (q j) → (Tail X Y ⊕ Extra X) → ℝ,
    (∀ j, ∀ v : PPlace E (q j), sweepList1663 v.val M R U H h j (b j v) (w j v) ord (f j v)) ∧
    ∀ D : ℝ, (∑ z, ∑ j, ∑ v : PPlace E (q j), f j v z / D * Real.log (Nat.card (rf186 v.val))) =
      (∑ j, (H - h j) * (Module.finrank ℚ E : ℝ) * Real.log (q j)) / 2 / D := by
  obtain ⟨b,w,hw,_,hs⟩ := residue1653 hq ht H h ha hh
  refine ⟨b,w,hw,fun ord => ?_⟩
  choose f hf using fun j v => offers1663 (hw j v) ord
  refine ⟨f,hf,fun D => ?_⟩
  rw [← hs,sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_mul,← Finset.sum_div,(hf j v).2.2,(hw j v).2.2.1,div_mul_eq_mul_div]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sweep1663
