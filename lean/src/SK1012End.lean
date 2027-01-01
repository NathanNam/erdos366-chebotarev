import SK1011End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype D]
    {κ : ℝ} {L : ScaledModel v κ} (c : Cut)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) (y : D → ∀ j, X j → L.R j)
set_option maxHeartbeats 6000000
set_option maxRecDepth 31000

theorem radial1012 [WindowLaws L]
    (hy : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (y i j))
    (p q : D → ℝ → ℝ) (hp : ∀ i, Radial 0 (p i)) (hq : ∀ i, Radial 0 (q i))
    {t : ℝ} (ht : 0 ≤ t) (he : ∀ i r, p i r + t = max t (q i r)) :
    (demand944 c A y p).raise t = Read.raise ⊥ t ⊔ demand944 c A y q := by
  refine Read.ext fun W x ha => ?_
  rw [sees_raise ht, sees944 c A y hy, sees_sup, sees_raise ht, sees_bot, sees944 c A y hy]
  apply and_congr_right
  intro hx
  have hd : W.At (up t) x := by simpa [World.shift_at] using hx.zero
  rw [and_iff_right ha]
  apply forall_congr'
  intro i
  rw [has_shift_neg, L.view_shift (hp i),zero_add,funext (he i),
    ← L.view_raise (hq i) ht,has_sup,has_tap]
  exact ⟨And.left,fun h => ⟨h,ha.typed (hy i),hd.map (y i)⟩⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.radial1012
