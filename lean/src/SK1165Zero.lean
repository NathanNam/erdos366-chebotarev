import SK1165Scale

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
set_option maxHeartbeats 12000000
variable {v : FinPlace E} {κ : ℝ} (M : ScaledModel v κ) (T : Test1162 E)

/- Spectral 5199–5205. Vanishes in all contexts, including at positive depths. -/
omit [IsGalois ℚ E] in
theorem padding1165 (w : Win E (env1162 T)) (hx : ∀ x, w.x x = 0)
    (D : Band) (h s : ℝ) :
    w.read M D h s = ⊥ := by
  apply le_bot_iff.mp
  refine Read.le_iff.mpr fun W x ha => ?_
  unfold Win.read
  refine (World.sees_read w.glob_typed).mpr ⟨ha.assigns,?_⟩
  simp only [hx]
  exact W.has_const _ (fun i => M.glob i 0)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.padding1165
