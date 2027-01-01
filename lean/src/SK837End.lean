import SK817End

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


open Finset WindowPrice
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
variable {I J C : Type} (B : I → Band) (u : I → C) (S : Finset I)
    {κ : ℝ} (hk : 0 < κ)

def endpoints837 (κ : ℝ) (b : Band) := (κ / b.hi,κ / b.lo)

def threshold837 (κ x : ℝ) (e g : C) (z : ℝ) : ℝ :=
  if g = e ∧ κ/z ≤ x then 1 else 0

include hk

theorem one837 (b : Band) (x : ℝ) (e g : C) :
    threshold837 κ x e g (κ/b.lo) - threshold837 κ x e g (κ/b.hi) =
      if g = e ∧ x ∈ b then 1 else 0 := by
  have r (l : ℝ) (hl : 0 < l) : κ/(κ/l) = l := by field_simp
  simp only [threshold837,r b.lo b.pos,r b.hi b.hi_pos,Band.mem_iff]
  by_cases h : g = e
  · rcases lt_or_ge x b.lo with hx|hx
    · simp [h,hx.not_ge,(hx.trans b.lt).not_ge]
    rcases lt_or_ge x b.hi with hy|hy
    · simp [h,hx,hy,hy.not_ge]
    simp [h,hx,hy,hy.not_gt]
  simp [h]

theorem support837 (e : C) (x : ℝ) :
    0 < tally817 S u (fun i => endpoints837 κ (B i)) (threshold837 κ x e) ↔
    ∃ i ∈ S, u i = e ∧ x ∈ B i := by
  simp only [tally817,endpoints837,one837 hk]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_pos,card_pos]
  simp only [Finset.Nonempty,mem_filter]

theorem match837 (D : J → Band) (v : J → C) (T : Finset J)
    (he : ∀ F, tally817 S u (fun i => endpoints837 κ (B i)) F =
      tally817 T v (fun j => endpoints837 κ (D j)) F) (e : C) (x : ℝ) :
    (∃ i ∈ S, u i = e ∧ x ∈ B i) ↔ ∃ j ∈ T, v j = e ∧ x ∈ D j := by
  rw [← support837 B u S hk,← support837 D v T hk,he]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.endpoints837
#print axioms Erdos366.Skeleton.Neutral.threshold837
#print axioms Erdos366.Skeleton.Neutral.one837
#print axioms Erdos366.Skeleton.Neutral.support837
#print axioms Erdos366.Skeleton.Neutral.match837
