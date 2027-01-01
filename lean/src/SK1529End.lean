import SK1529Raw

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


theorem compare1529 (G : ℕ) : Real.exp ((G:ℝ)^2) ≤ Real.exp ((G:ℝ)^4) := by
  apply Real.exp_le_exp.mpr
  rcases Nat.eq_zero_or_pos G with rfl|pos
  · norm_num
  exact pow_le_pow_right₀ (by exact_mod_cast pos : (1:ℝ) ≤ G) (by decide : 2 ≤ 4)

open Global366.GainLink.Packet

omit [IsGalois ℚ E] in
theorem extend1529 {cap : ℝ} (m : Move1493 d G cap) :
    ∃ z : Move1493Wide d G cap, z.j = m.j ∧ z.M = m.M ∧ z.h = m.h := by
  exact ⟨⟨m.j,m.M,m.h,m.basis,fun i j σ => (m.size i j σ).trans (compare1529 G),
    m.order,m.range⟩,rfl,rfl,rfl⟩

omit [IsGalois ℚ E] in
theorem restrict1529 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (q : ∀ G : ℕ, Fin (G^2) → Readings E (Alphabet d) G)
    (h : candidateUpper1529 d sys p₀ pr cap q) : candidateUpper d sys p₀ pr cap q := by
  intro ε he
  filter_upwards [h ε he] with G bound j M hm size h₀ ord r
  exact bound j M hm (fun i c σ => (size i c σ).trans (compare1529 G)) h₀ ord r

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.compare1529
#print axioms Erdos366.Skeleton.Neutral.extend1529
#print axioms Erdos366.Skeleton.Neutral.restrict1529
