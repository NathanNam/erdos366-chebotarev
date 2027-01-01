import R68PartitionBase

namespace Erdos366.Rho
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Filter MeasureTheory
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Profile Erdos366.Columns

/-- Spectral.tex 7023–7025. A window on any bounded band splits into
finitely many windows on simple bands, preserving its energy bound at
each stage. This includes zero energy. -/
theorem by_simple {q X : ℝ} (hq : 1 < q) (hX : 0 ≤ X) (P : (ℝ → ℝ) → Prop)
    (tile : ∀ b : Set ℝ, IsBand b → SimpleBand q b → ∀ f, Window 0 f →
      (∀ r, 0 < r → f r ≤ level b X r) → P f)
    (join : ∀ f g, Window 0 f → Window 0 g → (∀ r, 0 < r → r * f r ≤ X) →
      (∀ r, 0 < r → r * g r ≤ X) → P f → P g → P (f ⊔ g))
    (congr : ∀ f g, Window 0 f → Window 0 g → f =ᵐ[logHaar] g → P f → P g)
    {b : Set ℝ} (hb : IsBand b) (f : ℝ → ℝ) (hf : Window 0 f)
    (he : ∀ r, 0 < r → f r ≤ level b X r) : P f := by
  obtain ⟨a,u,ha,_,hbnd⟩ := hb.compactRange
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (u/a) hq
  have hupper := (div_lt_iff₀ ha).mp hn
  have hsub : b ⊆ Ico a (q^n*a) := fun _ h => ⟨(hbnd h).1,(hbnd h).2.trans_lt hupper⟩
  clear hbnd hn hupper
  induction n generalizing b f with
  | zero =>
    rw [pow_zero,one_mul,Ico_self] at hsub
    exact tile b hb (simple_of_range hq ha (hsub.trans (empty_subset _))) f hf he
  | succ n ih =>
    let c := q^n*a
    have hc : 0 < c := mul_pos (pow_pos (zero_lt_one.trans hq) _) ha
    rw [pow_succ',mul_assoc] at hsub
    let s := b ∩ Iio c
    let t := b ∩ Ici c
    have hs : IsBand s := hb.subset inter_subset_left
      (hb.measurable.inter measurableSet_Iio)
    have ht : IsBand t := hb.subset inter_subset_left
      (hb.measurable.inter measurableSet_Ici)
    have hsc : s ⊆ Ico a (q^n*a) := fun _ h => ⟨(hsub h.1).1,h.2⟩
    have htc : t ⊆ Ico c (q*c) := fun _ h => ⟨h.2,(hsub h.1).2⟩
    have hst : b ⊆ s ∪ t := by
      intro r h
      rcases lt_or_ge r c with h'|h'
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr ⟨h,h'⟩
    have energy (w : Set ℝ) (r : ℝ) (hr : 0 < r) :
        r * (f ⊓ level w X) r ≤ X := by
      rw [Pi.inf_apply]
      exact (mul_le_mul_of_nonneg_left inf_le_right hr.le).trans (level_energy w hX r hr)
    have hs' : Window 0 (f ⊓ level s X) := hf.inf (level_window hs hX)
    have ht' : Window 0 (f ⊓ level t X) := hf.inf (level_window ht hX)
    refine congr _ f (hs'.sup ht') hf (split_rejoin hX hst he)
      (join _ _ hs' ht' (energy s) (energy t) ?_ ?_)
    · exact ih hs _ hs' (fun _ _ => inf_le_right) hsc
    · exact tile t ht (simple_of_range hq hc htc) _ ht' (fun _ _ => inf_le_right)

end
end Erdos366.Rho
