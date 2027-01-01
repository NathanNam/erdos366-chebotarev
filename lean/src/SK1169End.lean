import SK1169Joined
import SK1169Choose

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
theorem prepare1169 (T : Test1162 E) (V : Finset (FinPlace E))
    (hv : ∀ i z v, 1 < (v : FinPlace E).abv (arg1162 T i z) → v ∈ V) :
    ∃ U : Fin T.m → Win E (env1162 T),
      (∀ i, (U i).cut = (T.w i).cut) ∧
      (∀ i z, arg1162 (replace1169 T U) i z = arg1162 T i z) ∧
      (∀ i v, v ∉ V → (v : FinPlace E).abv ((U i).d:E) = 1) ∧
      (∀ i, (U i).tau = 0) ∧
      (∀ i, (∀ z, IsIntegral ℤ (arg1162 T i z)) → (U i).d = 1) ∧
      (∀ D, allowed1162 D T → allowed1162 D (replace1169 T U)) ∧
      ∀ {v : FinPlace E} {κ : ℝ} (M : ScaledModel v κ) [M.WindowLaws]
        (a : ℝ) (δ : Fin T.m → ℝ),
        reading1165 M (replace1169 T U) a δ = reading1165 M T a δ ∧
        value1162 M (replace1169 T U) a δ = value1162 M T a δ := by
  choose U hc hx hs ht hi using fun i => normalized1169 (T.w i) V (hv i)
  exact ⟨U,hc,hx,hs,ht,hi,fun D hd => directions1169 T U D hd hc,
    fun M _ a δ => ⟨joined1169 M T U hc hx a δ,original1169 M T U hc hx a δ⟩⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prepare1169
