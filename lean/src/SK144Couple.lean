import SK144Lab
import SK144Background

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)

variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G) (l k : ℕ)
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
attribute [local instance] Erdos366.Columns.library_profiles

/-- Conditions on one actual pair of environments. The free side reading
is on the spare environment only. The upgrade cost is unnormalised. -/
def jointReading (Z : ScaledModel v.val a.κ₀) : Prop :=
  let X := first d a
  let Y := spare d a
  let S₁ := changed d b t U a l p v
  let F := reserveTop d l k Y b.pr
  let M := mixedTest d a b.pr l (localBasis d b p v) (localDepth d b t U p v)
  let R : Read Z.series (fun _ => X.env.prod Y.env) :=
    (M.read Z).comap (fun _ => ⇑(iso d a))
  ∃ (T D : Read Z.series (fun _ => Y.env)),
    T.right (fun _ => X.env) ≤ R ∧
    (S₁.read Z).left (fun _ => Y.env) ≤ R ⊔ D.right (fun _ => X.env) ∧
    (F.read Z).cost ≤ T.cost + (Asymptotic.const Z.U
      (normalizer X * (extensionLength d b a l k - overlap d b t p v)))

theorem rawCost (Z : ScaledModel v.val a.κ₀) (h : jointReading d b t U p v a l k Z) :
    Z.testPrice.cost (changed d b t U a l p v) +
      Z.testPrice.cost (reserveTop d l k (spare d a) b.pr) ≤
      Z.testPrice.cost (mixedTest d a b.pr l (localBasis d b p v) (localDepth d b t U p v)) +
      normalizer (first d a) * (extensionLength d b a l k - overlap d b t p v) := by
  obtain ⟨T,D,ht,hs,hc⟩ := h
  rw [← Asymptotic.const_le (u := Z.U)]
  simp only [map_add, Z.const_testPrice]
  calc
    _ ≤ _ := add_le_add le_rfl hc
    _ ≤ _ := by
      rw [← add_assoc]
      apply add_le_add _ le_rfl
      rw [← Read.cost_comap (.of_forall fun _ => iso_env d a)]
      exact Read.cost_decouple ht D hs

theorem normalize {x y z b₁ b₂ b₃ N c : ℝ} (hn : 0 < N) (hb : b₃ = b₁ + b₂)
    (h : x+y ≤ z+N*c) : (x-b₁)/N + (y-b₂)/N - c ≤ (z-b₃)/N := by
  rw [← add_div,sub_le_iff_le_add,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
  linarith only [h,hb]

theorem fromJoint (h : ∀ Z, jointReading d b t U p v a l k Z) :
    perLab d b t U p v a l k := by
  intro Z
  have hn : 0 < normalizer (first d a) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr a.many) (Erdos366.LeafScale.batch_pos G)) a.out.mass_pos
  exact normalize hn (background_eq d a Z) (rawCost d b t U p v a l k Z (h Z))

end
end Erdos366.Skeleton.Neutral
