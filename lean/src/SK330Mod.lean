import SK302End
import H57Lift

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


open Erdos366.Hermite
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]

/-- A perturbed Hermite coefficient agrees with the original monomial
modulo any principal ideal. Both arguments may change. -/
theorem divisible330 (b : ℕ) (w : R) (u y : ι → R) (Z : Matrix ι ι R)
    (hy : ∀ i, w ∣ y i - u i) (hZ : ∀ i j, w ∣ Z i j) (k : ι →₀ ℕ) :
    w ∣ hermiteR b y Z k - ∏ i, u i ^ k i := by
  let I := Ideal.span ({w} : Set R)
  let f := Ideal.Quotient.mk I
  have huv : f ∘ y = f ∘ u := by
    funext i
    have hm : y i - u i ∈ I := Ideal.mem_span_singleton.mpr (hy i)
    exact sub_eq_zero.mp ((map_sub f _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
  have hv : Z.map f = 0 := by
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hZ i j))
  apply Ideal.mem_span_singleton.mp
  change _ ∈ I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f _ = _
  rw [map_sub,hermiteR_map,huv,hv,hermiteR_monomial,map_prod]
  simp only [Function.comp_apply,map_pow,sub_self]

theorem split330 (b : ℕ) (w c : R) (u y : ι → R) (Z : Matrix ι ι R)
    (hy : ∀ i, w ∣ y i - u i) (hZ : ∀ i j, w ∣ Z i j) (k : ι →₀ ℕ) :
    ∃ a : R, (k = 0 → a = 0) ∧ c * hermiteR b y Z k =
      c * (∏ i, u i ^ k i) + w*a := by
  by_cases h : k = 0
  · exact ⟨0, fun _ => rfl, by simp [h,hermiteR_zero]⟩
  obtain ⟨d,hd⟩ := divisible330 b w u y Z hy hZ k
  refine ⟨c*d,fun hh => (h hh).elim,?_⟩
  rw [sub_eq_iff_eq_add.mp hd]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.divisible330
#print axioms Erdos366.Skeleton.Neutral.split330
