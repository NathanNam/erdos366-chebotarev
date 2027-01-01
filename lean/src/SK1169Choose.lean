import SK1169Retype
import SK1169Support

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


open Finset WindowPrice Profile
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
variable {v : FinPlace E} {κ : ℝ} (M : ScaledModel v κ) {X : Type} {A : Env X}

omit [IsGalois ℚ E] in
theorem normalized1169 [Finite X] (w : Win E A) (V : Finset (FinPlace E))
    (hv : ∀ z v, 1 < (v : FinPlace E).abv ((w.x z:E) / (w.d:E)) → v ∈ V) :
    ∃ u : Win E A, u.cut = w.cut ∧ (∀ z, (u.x z:E) / (u.d:E) = (w.x z:E) / (w.d:E)) ∧
      (∀ v : FinPlace E, v ∉ V → v.abv (u.d:E) = 1) ∧ u.tau = 0 ∧
      ((∀ z, IsIntegral ℤ ((w.x z:E) / (w.d:E))) → u.d = 1) := by
  let x := fun z => (w.x z:E) / (w.d:E)
  obtain ⟨c,hc,hv',hcl,hone⟩ : ∃ c : 𝓞 E, c ≠ 0 ∧
      (∀ v : FinPlace E, v ∉ V → v.abv (c:E) = 1) ∧
      (∀ z, IsIntegral ℤ ((c:E) * x z)) ∧ ((∀ z, IsIntegral ℤ (x z)) → c = 1) := by
    by_cases h : ∀ z, IsIntegral ℤ (x z)
    · exact ⟨1,one_ne_zero,fun _ _ => by simp,fun z => by simpa using h z,fun _ => rfl⟩
    obtain ⟨d,hd,hs,hi⟩ := support1169 x V hv
    exact ⟨d,hd,hs,hi,fun g => False.elim (h g)⟩
  let u : Win E A := ⟨w.cut,fun z => ⟨_,hcl z⟩,retype1169 w c hcl,c,hc,0,le_rfl⟩
  refine ⟨u,rfl,fun z => ?_,hv',rfl,hone⟩
  change ((c:E) * x z) / (c:E) = x z
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hc)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.normalized1169
