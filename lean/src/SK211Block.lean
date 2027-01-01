import SK211Clear
import SK202Scaled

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


open ShortRows Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
variable (b : Stage d)

omit [Fintype S] in
theorem blockColumn211 (n : ℕ) (h : Option S) (k : Idx n h) :
    block (column n h k) = h := by cases h <;> rfl

theorem blockSum211 {R : Type} [CommRing R] (n : ℕ) (h : Option S)
    (a f : Coord n S → R) :
    (∑ i : Coord n S, (if block i = h then a i else 0) * f i) =
      ∑ j : Idx n h, a (column n h j) * f (column n h j) := by
  rw [Fintype.sum_sum_type]
  cases h with
  | none =>
    simp only [block,Sum.elim_inl,Sum.elim_inr,Option.some_ne_none,↓reduceIte,
      zero_mul,Finset.sum_const_zero,add_zero]
    rfl
  | some k =>
    change _ = ∑ _ : Fin 1, a (.inr k) * f (.inr k)
    simp [block,ite_mul]

omit [IsGalois ℚ E] in
theorem earlier211 (h : Option S) (k : Idx n h)
    (g : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) (hk : 0 < orders d h g u k)
    (M : 𝓞 E) (B : Coord n S → 𝓞 E)
    (he : ∀ c, (B c : E) = M * d.rows.finalRows g u (column n h k) c)
    {j : Coord n S} (hne : B j ≠ if block j = h then B j else 0) :
    d.form.priority (block j) < d.form.priority h := by
  by_contra! hl
  rcases hl.eq_or_lt with hl|hl
  · exact hne (by rw [d.form.unique hl.symm,ite_eq_left rfl])
  have hz := d.form.later g u hu (column n h k) hk j
    (by rw [blockColumn211];exact hl)
  have h0 : B j = 0 := by
    have hh := he j
    rw [hz,mul_zero] at hh
    exact_mod_cast hh
  exact hne (by simp [h0])

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.blockColumn211
#print axioms Erdos366.Skeleton.Neutral.blockSum211
#print axioms Erdos366.Skeleton.Neutral.earlier211
