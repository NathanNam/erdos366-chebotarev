import SK184Cold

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


open WindowPrice Profile Spectral

omit [NumberField E] [IsGalois ℚ E] in
/-- Reconstruction after clearing each row by its own nonzero
denominator. The denominators are supplied by the caller so that
their finite-place support can be controlled independently. -/
theorem clearedInverse201 {I : Type} [Fintype I]
    (χ : Module.Basis I E (I → E)) (den : I → 𝓞 E) (num : I → I → 𝓞 E)
    (hd : ∀ i, den i ≠ 0) (hn : ∀ i k, (num i k : E) = (den i : E) * χ i k)
    (Y : I → 𝓞 E) (k : I) :
    (Y k : E) = ∑ i, (χ.repr (Pi.single k 1) i / (den i : E)) *
      ((∑ l, num i l * Y l : 𝓞 E) : E) := by
  let a (i : I) := χ.repr (Pi.single k 1) i
  have hrow (i : I) :
      ((∑ l, num i l * Y l : 𝓞 E) : E) = den i * ∑ l, χ i l * (Y l : E) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    exact (congrArg (· * (Y l : E)) (hn i l)).trans (mul_assoc _ _ _)
  calc
    _ = ∑ l, (Pi.single k 1 : I → E) l * (Y l : E) := by simp [Pi.single_apply]
    _ = ∑ l, ∑ i, a i * (χ i l * (Y l : E)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have ha : ∑ i, a i * χ i l = (Pi.single k 1 : I → E) l := by
        simpa [a] using congrFun (χ.sum_repr (Pi.single k 1)) l
      rw [← ha, Finset.sum_mul]
      simp_rw [mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have he : (den i : E) ≠ 0 := by exact_mod_cast hd i
      rw [hrow, ← Finset.mul_sum, ← mul_assoc, div_mul_cancel₀ _ he]

omit [IsGalois ℚ E] in
/-- At scale zero the inverse coefficients consume no height. Thus
the readings of every cleared row on a band supply each coordinate
on that same band, in arbitrary finite dimension. -/
theorem inverse201 {I : Type} [Fintype I] {v : FinPlace E}
    {Z : ScaledModel v 0} {W : World Z.series} {c : Cut} {D : Band} {t : ℝ}
    (χ : Module.Basis I E (I → E)) (den : I → 𝓞 E) (num : I → I → 𝓞 E)
    (hd : ∀ i, den i ≠ 0) (hn : ∀ i k, (num i k : E) = (den i : E) * χ i k)
    (Y : I → W.Val (fun _ => 𝓞 E))
    (hy : ∀ i, Z.RealizesProfile W c (D.up 0 t) (fun j ω => ∑ k, num i k * Y k j ω))
    (k : I) : Z.RealizesProfile W c (D.up 0 t) (Y k) := by
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ
    (fun i => χ.repr (Pi.single k 1) i / (den i : E)) (fun i _ => hy i)
    (fun j ω => ?_) (fun _ _ => (D.window_up ..).toRadial)
    (D.window_up ..).toRadial (by simp)
  exact clearedInverse201 χ den num hd hn (fun l => Y l j ω) k

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clearedInverse201
#print axioms Erdos366.Skeleton.Neutral.inverse201
