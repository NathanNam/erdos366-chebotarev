import SK1530End
import C64Orbit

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


open MeasureTheory Finset Erdos366.Columns Erdos366.Phases OAI.NumberTheory.Beal.Profile
open Real
variable {β : Type} {m : ℕ} {p g c : ℝ} {t : Fin m → ℝ}
    (F : Finset β) (D : β → Band) (b : β → Fin m)

theorem span1565 : IsBand (⋃ i ∈ F, (D i : Set ℝ)) := by
  induction F using Finset.induction_on with
  | empty => simpa using IsBand.empty
  | @insert i T _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (D i).isBand.union ih

theorem inject1565 (hp : 0 < p) (ht : Injects g (log p) t)
    (hs : ∀ i ∈ F, ∀ x ∈ D i, |log x + c - t (b i)| ≤ g/2)
    {x : ℝ} (hx : 0 < x) {a d : ℤ} {i l : β}
    (hi : i ∈ F) (hl : l ∈ F) (ha : p^a*x ∈ D i) (hd : p^d*x ∈ D l) :
    b i = b l ∧ a = d := by
  have h := ht (b i) (b l) _ _ (a-d) (hs i hi _ ha) (hs l hl _ hd)
  have he : t (b i) + (log (p^a*x) + c - t (b i)) =
      t (b l) + (log (p^d*x) + c - t (b l)) + ((a-d:ℤ):ℝ)*log p := by
    rw [log_mul (zpow_ne_zero _ hp.ne') hx.ne',log_mul (zpow_ne_zero _ hp.ne') hx.ne',
      log_zpow,log_zpow,Int.cast_sub]
    ring
  exact ⟨(h he).1,sub_eq_zero.mp (h he).2.2⟩

theorem windows1565 (hp : 0 < p) (ht : Injects g (log p) t)
    (hs : ∀ i ∈ F, ∀ x ∈ D i, |log x + c - t (b i)| ≤ g/2) :
    ∃ U : Set ℝ, IsBand U ∧ SimpleBand p U ∧ ∀ i ∈ F, (D i : Set ℝ) ⊆ U := by
  refine ⟨_,span1565 F D,?_,fun i hi => Set.subset_iUnion₂ (s := fun j _ => (D j : Set ℝ)) i hi⟩
  filter_upwards [logHaar_ae_pos] with x hx
  intro a d ha hd
  obtain ⟨i,hi,ha⟩ := Set.mem_iUnion₂.mp ha
  obtain ⟨l,hl,hd⟩ := Set.mem_iUnion₂.mp hd
  exact (inject1565 F D b hp ht hs hx hi hl ha hd).2

theorem separated1565 (hp : 0 < p) (ht : Injects g (log p) t)
    (hs : ∀ i ∈ F, ∀ x ∈ D i, |log x + c - t (b i)| ≤ g/2)
    (same : ∀ i ∈ F, ∀ l ∈ F, i ≠ l → b i = b l → Disjoint (D i : Set ℝ) (D l : Set ℝ)) :
    ∀ i ∈ F, ∀ l ∈ F, i ≠ l → Disjoint (D i : Set ℝ) (D l : Set ℝ) := by
  intro i hi l hl ne
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have h₀ := (D i).pos.trans_le (Band.mem_iff.mp hx).1
  have e := inject1565 F D b hp ht hs h₀ (a:=0) (d:=0) hi hl
    (by simpa using hx) (by simpa using hy)
  exact Set.disjoint_left.mp (same i hi l hl ne e.1) hx hy

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.span1565
#print axioms Erdos366.Skeleton.Neutral.inject1565
#print axioms Erdos366.Skeleton.Neutral.windows1565
#print axioms Erdos366.Skeleton.Neutral.separated1565
