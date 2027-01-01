import SK1693End
import SK1686End
import SK1614End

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


open Finset Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
omit [IsGalois ℚ E]
set_option maxHeartbeats 1300000
set_option maxRecDepth 16500

variable {A : Type} [Fintype A]
  (M : Fin (G^2) → Rows d) (q : Fin (G^2) → Fin (Count d) → ℕ)
  (H : ℝ) (h : Fin (Count d) → ℝ)
  (f : Fin (G^2) → Gal(E/ℚ) → Fin d.mesh.N → Fin (Fintype.card L) → A → ℝ)
  (r : ∀ j i, PPlace E (q j i) → A → ℝ)
  (D : ℝ) (W : (Fin (G^2) × Fin d.mesh.N) → Band)

theorem jets1701
    (hf : ∀ j g m a, (∑ z, f j g m a z) =
      (∑ i ∈ pivots (jetSubspace d (M j) 1 g (middle1567 d m) (a.val+1)), (H-h i))/2)
    (hW : ∀ j m, (W (j,m)).len = (piece1567 d m).len) :
    (∑ z, ∑ g, ∑ c : Fin (G^2) × Fin d.mesh.N, ∑ i, (W c).len *
      pad1693 (fun a => f c.1 g c.2 a z / D) i) =
    ∑ j, (∑ i, (H-h i)*deduction d (M j) i)/2/D := by
  calc
    _ = ∑ z, ∑ j, ∑ g, ∑ m, ∑ i, (piece1567 d m).len *
        pad1693 (fun a => f j g m a z / D) i := by
      refine sum_congr rfl fun z _ => ?_
      conv_rhs => rw [sum_comm]
      simp only [Fintype.sum_prod_type,hW]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => padded1693 d (M j) H h (f j) D (hf j)

theorem aggregate1701
    (hq : Function.Injective (fun u : Fin (G^2) × Fin (Count d) => q u.1 u.2))
    (hf : ∀ j g m a, (∑ z, f j g m a z) =
      (∑ i ∈ pivots (jetSubspace d (M j) 1 g (middle1567 d m) (a.val+1)), (H-h i))/2)
    (hr : ∀ j, (∑ z, ∑ i, ∑ w : PPlace E (q j i), r j i w z / D * Real.log (Nat.card (rf186 w.val))) =
      (∑ i, (H-h i) * (Module.finrank ℚ E : ℝ) * Real.log (q j i))/2/D)
    (hW : ∀ j m, (W (j,m)).len = (piece1567 d m).len) :
    ∃ s : residueSlots1672 E (aux1680 q) → A → ℝ,
      (∀ j i w, s (reindex1686 q E hq ⟨j,i,w⟩) = r j i w) ∧
      (∑ z, ((∑ g, ∑ c : Fin (G^2) × Fin d.mesh.N, ∑ i, (W c).len *
          pad1693 (fun a => f c.1 g c.2 a z / D) i) +
        ∑ x, s x z / D * Real.log (Nat.card (rf186 x.2.val)))) =
          ((∑ j, delta1614 d (M j) (q j) H h) / D) / 2 := by
  obtain ⟨s,hs,_,sumAt⟩ := aggregate1686 q hq r
  refine ⟨s,hs,?_⟩
  have hres : (∑ z, ∑ x, s x z / D * Real.log (Nat.card (rf186 x.2.val))) =
      ∑ j, (∑ i, (H-h i) * (Module.finrank ℚ E : ℝ) * Real.log (q j i))/2/D := by
    simp_rw [sumAt]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => hr j
  rw [sum_add_distrib,jets1701 d M H h f D W hf hW,hres,← sum_add_distrib]
  conv_rhs => rw [sum_div,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_div,← add_div,← sum_add_distrib]
  have hd : (∑ i, ((H-h i)*deduction d (M j) i +
      (H-h i)*(Module.finrank ℚ E : ℝ)*Real.log (q j i))) = delta1614 d (M j) (q j) H h := by
    unfold delta1614
    exact sum_congr rfl fun i _ => by ring
  rw [hd]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.jets1701
#print axioms Erdos366.Skeleton.Neutral.aggregate1701
