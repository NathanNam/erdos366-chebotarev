import SK1560End
import U68Guard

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


open Finset Erdos366.Rho Erdos366.SplitDigits Erdos366.Raise Erdos366.Product
open OAI.NumberTheory.Beal.Profile
variable {v : FinPlace E} {κ H T a : ℝ} {Z : ScaledModel v κ} {I : Sector}
    {g : Gal(E/ℚ)} {q N r s : ℕ} {W : World Z.series} {D : Band}
set_option maxHeartbeats 900000

theorem lower1678 (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hs : r < s) (ha : 0 ≤ a) (hH : 0 ≤ H) (ht : H ≤ T)
    (he : D.hi*(a+T) ≤ Erdos366.Rho.top v.resPrime N r s) :
    arithmetic Z I (incl v) g 0 q r s (D.up 0 (a+H)) ≤
      arithmetic Z I (incl v) g a q r s (D.up 0 T) := by
  have h₀ := add_nonneg ha hH
  have h₁ := add_nonneg ha (hH.trans ht)
  have hlow : lowered (a-0) (D.up 0 (a+T)) = D.up 0 T := by
    funext z
    unfold lowered
    rw [sub_zero]
    by_cases hz : z ∈ D
    · rw [D.up_of_mem _ _ hz,D.up_of_mem _ _ hz,max_eq_right h₁,add_sub_cancel_left]
    · rw [D.up_of_notMem _ _ hz,D.up_of_notMem _ _ hz,max_eq_left (sub_nonpos.mpr ha)]
  have h := raise_floor Z I (incl v) g ha hκ hs hn (by omega : 0 < r) hr
    D.isBand (f := D.up 0 (a+T)) (lowProfile211 D.pos h₁ he)
  rw [hlow] at h
  rw [← h]
  refine le_sup_of_le_left ?_
  refine (guard_jet Z I (incl v) g hκ hq hn hr hs le_rfl le_rfl D.isBand
    h₁ ?_ (D.window_up 0 (a+H)) ?_ ?_).2
  · exact Eventually.of_forall fun z hz => (mul_le_mul_of_nonneg_right hz.2.le h₁).trans he
  · exact Eventually.of_forall fun z hz => D.up_of_notMem _ _ hz
  · exact Eventually.of_forall fun z hz => by
      rw [D.up_of_mem _ _ hz,max_eq_right h₀]; exact add_le_add_right ht a

theorem weighted1678 (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hs : r < s) (hH : 0 ≤ H)
    (he : D.hi*H ≤ Erdos366.Rho.top v.resPrime N r s)
    {B : Type} (F : Finset B) (m : B → ModO E (v.resPrime.val^r))
    (X : B → W.Val (fun _ => ModO E (v.resPrime.val^r)))
    (hx : ∀ b ∈ F, W.Has (arithmetic Z I (incl v) g 0 q r s (D.up 0 H)) (X b)) :
    W.Has (arithmetic Z I (incl v) g 0 q r s (D.up 0 H)) (fun j ω => ∑ b ∈ F, m b * X b j ω) := by
  obtain ⟨t,ht,h⟩ := Erdos366.Scale.scalars Z I (incl v) g 0 hκ hq hn le_rfl hr hs
    D.isBand (f:=D.up 0 H) (lowProfile211 D.pos hH he)
  have step (b) (hb : b ∈ F) :
      W.Has (arithmetic Z I (incl v) g 0 q r s (D.up 0 H)) (fun j ω => m b * X b j ω) :=
    (World.has_pull.mp (World.Has.mono (hx b hb) (h.1 (m b)))).2
  refine (World.has_sum (d := F) step).congr ?_
  exact .of_forall fun _ => funext fun _ => by simp only [Finset.sum_apply]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lower1678
#print axioms Erdos366.Skeleton.Neutral.weighted1678
