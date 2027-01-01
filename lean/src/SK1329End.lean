import SK1328End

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


open Finset Real Sensor Profile Asymptotic ScaledModel
set_option maxHeartbeats 850000
set_option maxRecDepth 32000
variable {ι κ : Type} {u : Ultrafilter ι} {v : Ultrafilter κ}
  (f g : ι → κ → ℝ) (b : ι → ℝ) (E : ℝ)
  (hl : ∀ᶠ i in u, Tendsto (f i) v (𝓝 (real1046 v (f i))) ∧
      Tendsto (g i) v (𝓝 (real1046 v (g i))))

include hl in
theorem combine1329 :
    Asymptotic.mk (tensor u v) (fun j => f j.1 j.2) -
      Asymptotic.mk (tensor u v) (fun j => b j.1) -
      Asymptotic.mk (tensor u v) (fun j => g j.1 j.2) =
    Asymptotic.pack u v (fun i => Asymptotic.const v
      (real1046 v (f i) - b i - real1046 v (g i))) := by
  have he : Asymptotic.pack u v
      (fun i => Asymptotic.mk v (f i) - Asymptotic.const v (b i) - Asymptotic.mk v (g i)) =
      Asymptotic.pack u v (fun i => Asymptotic.const v
        (real1046 v (f i) - b i - real1046 v (g i))) := by
    refine pack_congr ?_
    filter_upwards [hl] with i hi
    rw [mk_eq_const.mpr hi.1,mk_eq_const.mpr hi.2,map_sub,map_sub]
  rw [pack_sub,pack_sub,pack_mk,pack_mk,pack_const,outer_mk] at he
  exact he

include hl in
theorem upper1329 (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u,
    real1046 v (f i) - b i - real1046 v (g i) ≤ E + ε) :
    Asymptotic.mk (tensor u v) (fun j => f j.1 j.2) -
      Asymptotic.mk (tensor u v) (fun j => b j.1) -
      Asymptotic.mk (tensor u v) (fun j => g j.1 j.2) ≤ Asymptotic.const _ E := by
  rw [combine1329 f g b hl,← pack_const_const]
  apply pack_le.mpr
  intro ε hε
  filter_upwards [h ε hε] with i hi
  rw [← map_add]
  exact Asymptotic.const_le.mpr hi

include hl in
theorem absolute1329 (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u,
    |real1046 v (f i) - b i - real1046 v (g i)| ≤ E + ε) :
    ∃ δ : ℝ, |δ| ≤ E ∧
    Asymptotic.mk (tensor u v) (fun j => f j.1 j.2) -
      Asymptotic.mk (tensor u v) (fun j => b j.1) -
      Asymptotic.mk (tensor u v) (fun j => g j.1 j.2) = Asymptotic.const _ δ := by
  rw [combine1329 f g b hl]
  let x := Asymptotic.pack u v (fun i => Asymptotic.const v
    (real1046 v (f i) - b i - real1046 v (g i)))
  have hab : |x| ≤ Asymptotic.const _ E := by
    unfold x
    rw [← pack_abs,← pack_const_const]
    apply pack_le.mpr
    intro ε hε
    filter_upwards [h ε hε] with i hi
    rw [← map_add,← Asymptotic.const_abs]
    exact Asymptotic.const_le.mpr hi
  have h₁ := abs_le.mp hab
  have e : Asymptotic.const _ (Asymptotic.st x) = x :=
    const_st (by rw [map_neg]; exact h₁.1 : Asymptotic.const _ (-E) ≤ x) h₁.2
  refine ⟨Asymptotic.st x,?_,e.symm⟩
  apply (Asymptotic.const_le (u:=tensor u v)).mp
  rwa [Asymptotic.const_abs,e]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.combine1329
#print axioms Erdos366.Skeleton.Neutral.upper1329
#print axioms Erdos366.Skeleton.Neutral.absolute1329
