import SK244Rms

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


open Finset
open scoped BigOperators
variable (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L)

theorem strict244 {X : Type} [Fintype X] [Nonempty X] {f g : X → ℝ}
    (h : ∀ x, f x < g x) : (𝔼 x, f x) < 𝔼 x, g x := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact Finset.expect_lt_expect (fun x _ => (h x).le) ⟨x,mem_univ x,h x⟩

omit [IsGalois ℚ E] in
/-- Pool over all embeddings, batch coordinates and assignments. The
linear excess in bill244 can have either sign before this operation. -/
theorem pooled244 (g : Gal(E/ℚ)) {K B : ℝ} (hK : 0 ≤ K)
    (f : (E →+* ℂ) → Fin (batch G) → (p.pkt a (.inl (.inl i))).Ω → ℝ) :
    let y := Real.sqrt (1 + rmsCap d p a i l ^ 2)
    (∀ φ k z, f φ k z < B + K * ((‖φ (g (sample244 d p a i l k z))‖^2+1)/y^2-1)) →
      (𝔼 φ, 𝔼 k, 𝔼 z, f φ k z) < B := by
  intro y h
  have : Nonempty (Fin (batch G)) := Fin.pos_iff_nonempty.mp
    (Nat.cast_pos.mp (batch_pos G))
  have h1 := floor244 d p a i l
  have hy : 0 < y := zero_lt_one.trans_le h1
  have eq : y^2 = 1 + rmsCap d p a i l ^ 2 := Real.sq_sqrt (by positivity)
  refine lt_of_lt_of_le (strict244 fun φ => strict244 fun k => strict244 fun z => h φ k z) ?_
  simp only [expect_add_distrib,Fintype.expect_const,← mul_expect,expect_sub_distrib,← expect_div]
  apply add_le_of_nonpos_right
  apply mul_nonpos_of_nonneg_of_nonpos hK
  rw [sub_nonpos,div_le_one (pow_pos hy 2),eq,add_comm]
  exact add_le_add le_rfl (rms244 d p a i l g)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.strict244
#print axioms Erdos366.Skeleton.Neutral.pooled244
