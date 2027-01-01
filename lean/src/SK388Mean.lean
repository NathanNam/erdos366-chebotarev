import SK181AuxPaired
import SK260Hom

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


open Erdos366.PacketCosts OAI.NumberTheory.Beal.WindowPrice Finset
open OAI.NumberTheory.Beal.WindowPrice.Pool
variable {r c : ℝ}

def factors388 (hr : 0 < r) (N : ℕ) (i : Fin (N+1)) : Factor :=
  ⟨r^i.val,pow_pos hr _⟩

theorem total388 (hr : 0 < r) (N : ℕ) (g : Factor) :
    g.val ≤ ∑ i : Fin (N+1), (g * factors388 hr N i).val := by
  have h := Finset.single_le_sum (s:=univ)
    (f:=fun i => (g * factors388 hr N i).val)
    (fun i _ => (g * factors388 hr N i).property.le) (mem_univ 0)
  have he : (g * factors388 hr N 0).val = g.val := by
    change g.val*r^(0 : Fin (N+1)).val = _
    simp
  exact he.ge.trans h

theorem remove388 {f : Factor → ℝ} (hf : Mean.Bdd f) (hr : 0 < r)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (h : ∃ᶠ N : ℕ in atTop, ∀ g : Factor,
      ∑ i, (g * factors388 hr N i).val * f (g * factors388 hr N i) ≤
        (∑ i, (g * factors388 hr N i).val) * c + g.val*a N) :
    dilation f ≤ c := by
  by_contra! hn
  have ht : Tendsto (fun n => c + |a n|) atTop (𝓝 c) := by
    simpa only [abs_zero,add_zero] using ha.abs.const_add c
  obtain ⟨N,hN,hc⟩ := (h.and_eventually (ht.eventually (gt_mem_nhds hn))).exists
  apply hc.not_ge
  apply dilation_le hf (factors388 hr N)
  intro g
  exact (hN g).trans (by
    rw [mul_add]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (le_abs_self _) g.property.le).trans
      (mul_le_mul_of_nonneg_right (total388 hr N g) (abs_nonneg _))))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.factors388
#print axioms Erdos366.Skeleton.Neutral.total388
#print axioms Erdos366.Skeleton.Neutral.remove388
