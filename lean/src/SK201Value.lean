import SK201Sheet
import SK201Arch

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


open WindowPrice Erdos366.Skeleton.ShortRows
open OAI.NumberTheory.Beal.NeutralSubstitution
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  {m : ℕ} (R : Sheets201 E S n m) {δ : ℝ} (hδ : 0 < δ)
  (k : Option S × Gal(E/ℚ) → Fin m → ℕ)

omit [IsGalois ℚ E] in
theorem divideRow201 {I : Type} [Fintype I] (Q : Sheet201 E I) (i : I) (Y : I → 𝓞 E) :
    ((∑ u, Q.num i u * Y u : 𝓞 E) : E) / (Q.den i : E) =
      ∑ u, Q.χ i u * (Y u : E) := by
  rw [div_eq_iff, mul_comm, Finset.mul_sum]
  · push_cast
    exact Finset.sum_congr rfl fun u _ =>
      (congrArg (· * (Y u : E)) (Q.eqn i u)).trans (mul_assoc _ _ _)
  exact_mod_cast Q.ne i

def price201 (ρ η A : ℝ) (j : index201 d a (m := m)) : ℝ :=
  let h := j.2.2.2.2.1
  ρ ^ k (h,j.2.2.1) j.2.2.2.1 * (-delta d h + η) + A +
    Real.log (Fintype.card (Idx n h) : ℝ)

/-- Dividing by the genuine denominator leaves only the short
row and the finite original alphabet in the archimedean bound. -/
theorem value201 {ρ η A : ℝ}
    (hR : ∀ h σ i, shortSheet201 d b h σ η ρ (k (h,σ) i) (R h σ i))
    (hA : ∀ (j : tapIndex184 d a) (σ : Gal(E/ℚ)) (ω : (first d a).Ω) (φ : E →+* ℂ),
      ‖φ ((σ • signalY184 d a j ω : 𝓞 E) : E)‖ ≤ Real.exp A)
    (j : index201 d a (m := m)) (φ : E →+* ℂ) (ω : (first d a).Ω) :
    ‖φ (((rowWin201 d a R j).x ω : E) / ((rowWin201 d a R j).d : E))‖ ≤
      Real.exp (price201 d a k ρ η A j) := by
  obtain ⟨α,r,σ,i,h,u⟩ := j
  let Y := fun c : Idx n h => σ • signalY184 d a (α,r,ShortRows.column n h c) ω
  change ‖φ (((∑ c, (R h σ i).num u c * Y c : 𝓞 E) : E) /
    ((R h σ i).den u : E))‖ ≤ _
  rw [divideRow201]
  exact sumArch201 _ Y φ ((hR h σ i u).2.2 φ.toRatAlgHom)
    (fun c => hA (α,r,ShortRows.column n h c) σ ω φ)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.divideRow201
#print axioms Erdos366.Skeleton.Neutral.price201
#print axioms Erdos366.Skeleton.Neutral.value201
