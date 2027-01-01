import SK211Combine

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


open WindowPrice Profile Spectral NeutralSubstitution

omit [IsGalois ℚ E] in
/-- A possibly different unit may clear each pole. Inactive poles do
not require a reading. In particular the test need not contain a
spurious window for a zero-order row. -/
theorem poles211 {I : Type} [Fintype I] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {W : World Z.series} {d' : Cut} (D : Band)
    (Q : Sheet201 E I) (i : I) (X : I → W.Val (fun _ => 𝓞 E))
    (q : I → ℕ) (B : I → I → E) {t : ℝ}
    (hx : ∀ k, W.HasTapMod d' t 0 (X k))
    (e c : I → E) (he : ∀ k, v.abv (e k) ≤ 1)
    (hzero : ∀ k, q k = 0 → c k = 0)
    (hc : ∀ k, v.abv (c k) ≤ (v.resPrime.val:ℝ)^(q k))
    (hr : ∀ j, Q.χ i j = e j + ∑ k, c k * B k j)
    (hp : ∀ k, 0 < q k → ∃ (M : E) (Y : W.Val (fun _ => 𝓞 E)),
      v.abv M = 1 ∧
      (∀ j ω, (Y j ω : E) = M * ∑ l, B k l * (X l j ω : E)) ∧
      Z.RealizesProfile W d' (D.lid 0 t (κ * q k * Real.log v.resPrime.val)) Y) :
    Z.RealizesProfile W d' (D.lid 0 t (κ * -Real.log (v.abv (Q.den i : E))))
      (fun j ω => ∑ l, Q.num i l * X l j ω) := by
  have hh (k) : ∃ (M : E) (Y : W.Val (fun _ => 𝓞 E)),
      v.abv M = 1 ∧
      (c k ≠ 0 → ∀ j ω, (Y j ω : E) = M * ∑ l, B k l * (X l j ω : E)) ∧
      Z.RealizesProfile W d' (D.lid 0 t (κ * q k * Real.log v.resPrime.val)) Y := by
    by_cases hz : q k = 0
    · refine ⟨1,X k,map_one _,fun h => (h (hzero _ hz)).elim,?_⟩
      rw [hz,Nat.cast_zero,mul_zero,zero_mul,D.lid_zero]
      exact ScaledModel.RealizesProfile.up_of_exact (hx k) _
    obtain ⟨m,y,hm,hy,hp'⟩ := hp k (Nat.pos_of_ne_zero hz)
    exact ⟨m,y,hm,fun _ => hy,hp'⟩
  choose M Y hm hy hw using hh
  refine forward201 (D := D) (t := t) (Q.den i) _ (Sum.elim X Y)
    (Sum.elim e (fun k => c k / M k))
    (Sum.elim (fun _ => D.up 0 t) (fun k => D.lid 0 t (κ * q k * Real.log v.resPrime.val)))
    (Sum.rec (fun _ => D.window_up ..) (fun _ => D.window_lid ..))
    (Sum.rec (fun k => ScaledModel.RealizesProfile.up_of_exact (hx k) _) hw) ?_ ?_
  · intro j ω
    rw [Fintype.sum_sum_type]
    apply combine211 Q i e c M B hr (fun l => X l j ω) (fun k => Y k j ω)
    intro k hk
    refine ⟨?_,hy k hk j ω⟩
    intro h
    have h' := hm k
    rw [h,map_zero] at h'
    exact zero_ne_one h'
  rintro (k|k) hk r hr'
  · simp only [Sum.elim_inl,D.up_of_mem _ _ hr']
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos Z.nonneg
      (Real.log_nonpos (v.abv.nonneg _) (he k)))).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (D.pos.le.trans hr'.1))
  simp only [Sum.elim_inr,D.lid_of_mem _ _ _ hr']
  exact logPole211 Z.nonneg (D.pos.trans_le hr'.1) (q k) (c k) (M k) (hm k) (hc k) hk

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.poles211
