import SK1559End
import SK1615Choice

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal Finset
set_option maxHeartbeats 940000
set_option maxRecDepth 18000
variable {I : Type} [Fintype I] (P₀ : Readings E I G) (b : Fin (batch G)) (i : I)
    {v : FinPlace E} {κ H u w : ℝ} {Z : ScaledModel v κ}
    {g : Gal(E/ℚ)} {a N r s : ℕ}

omit [IsGalois ℚ E] in
theorem column1690 (α : Fin P₀.A) (y : P₀.Ω) :
    signal P₀ α b (ident1615 E I i) y =
      ∑ β, P₀.mix α β * P₀.value β b i y := by
  unfold signal
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp [ident1615]
  · intro j _ hj
    simp [ident1615,Ne.symm hj]

theorem combine1690 (α : Fin P₀.A) (hκ : 0 < κ) (ha : 1 ≤ a) (hn : 1 ≤ N)
    (hr : a+N-1 ≤ r) (hs : r < s) (hu : 0 < u) (hH : 0 ≤ H)
    (he : w*H ≤ Erdos366.Rho.top v.resPrime N r s)
    (R : Read Z.series (fun _ => P₀.env))
    (D : 𝓞 E) (unit : ∀ t : PPlace E v.resPrime.val, t.val.abv (D:E) = 1)
    {k : ℕ} (f : Fin k → Fin P₀.A) (c : Fin k → 𝓞 E) (A : Fin P₀.A → Prop)
    (eq : ∀ β, ¬A β → D * P₀.mix α β = ∑ z, c z * P₀.mix (f z) β)
    (hx : ∀ z, Read.tap (up H) (fun _ => signal P₀ (f z) b (ident1615 E I i)) ≤ R)
    (hy : ∀ β, A β → jet1559 P₀ Z g a r s (Set.Ico u w) H (P₀.value β b i) ≤ R) :
    jet1559 P₀ Z g a r s (Set.Ico u w) H (signal P₀ α b (ident1615 E I i)) ≤ R := by
  let n := fun β => D * P₀.mix α β - ∑ z, c z * P₀.mix (f z) β
  refine combine1559 P₀ hκ ha hn hr hs hu hH he R D unit
    (signal P₀ α b (ident1615 E I i)) c (fun z => signal P₀ (f z) b (ident1615 E I i))
    (univ.filter A) n (fun β => P₀.value β b i)
    (literal P₀ α b (ident1615 E I i)).typed
    (fun z => (literal P₀ (f z) b (ident1615 E I i)).typed)
    (fun β => P₀.typed β b i)
    hx (fun β h => hy β (mem_filter.mp h).2) ?_
  intro y
  rw [add_comm,←sub_eq_iff_eq_add]
  simp only [column1690,mul_sum]
  rw [show (∑ z, ∑ β, c z * (P₀.mix (f z) β * P₀.value β b i y)) =
      ∑ β, ∑ z, c z * (P₀.mix (f z) β * P₀.value β b i y) from sum_comm]
  rw [←sum_sub_distrib,sum_filter]
  refine sum_congr rfl fun β _ => ?_
  simp only [←mul_assoc,←sum_mul,←sub_mul]
  by_cases hβ : A β
  · rw [ite_eq_left hβ]
  rw [ite_eq_right hβ,eq β hβ,sub_self,zero_mul]

theorem filler1690 (α : Fin P₀.A) (hκ : 0 < κ) (ha : 1 ≤ a) (hn : 1 ≤ N)
    (hr : a+N-1 ≤ r) (hs : r < s) (hu : 0 < u) (hH : 0 ≤ H)
    (he : w*H ≤ Erdos366.Rho.top v.resPrime N r s)
    (R : Read Z.series (fun _ => P₀.env))
    (hy : ∀ β, jet1559 P₀ Z g a r s (Set.Ico u w) H (P₀.value β b i) ≤ R) :
    jet1559 P₀ Z g a r s (Set.Ico u w) H (signal P₀ α b (ident1615 E I i)) ≤ R := by
  exact combine1690 P₀ b i α hκ ha hn hr hs hu hH he R 1
    (fun _ => by simp) (k:=0) Fin.elim0 (fun _ => 0) (fun _ => True)
    (fun _ h => (h trivial).elim) (fun z => Fin.elim0 z) (fun β _ => hy β)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.column1690
#print axioms Erdos366.Skeleton.Neutral.combine1690
#print axioms Erdos366.Skeleton.Neutral.filler1690
